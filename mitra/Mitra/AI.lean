/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- Connects to the AI named in a config file.
import Lean.Data.Json

open Lean (Json toJson)

namespace mitra

-- The AI: where it is, which model to use, and the name of the environment variable that holds the key.
structure AI where
  url : String
  model : String
  key : Option String := none

-- Read a config file. Each line is `name = value`, and a line that starts with -- is a comment.
def readConfig (file : String) : IO (List (String × String)) := do
  let mut fields := []
  for line in (← IO.FS.lines file) do
    let line := line.trimAscii.toString
    if line = "" || line.startsWith "--" then continue
    match line.splitOn "=" with
    | name :: value@(_ :: _) =>
      fields := (name.trimAscii.toString, ("=".intercalate value).trimAscii.toString) :: fields
    | _ => throw (.userError s!"{file}: each line must be `name = value`")
  return fields

-- Refuse a text that has a secret from tools.config in it, even from a line that is switched off.
def noSecrets (text : String) : IO String := do
  if ← System.FilePath.pathExists "tools.config" then
    for line in (← IO.FS.lines "tools.config") do
      if let name :: value := (line.dropWhile fun c : Char => c = '-' || c = ' ').toString.splitOn "=" then
        let value := ("=".intercalate value).trimAscii.toString
        if ["password", "calendar", "search", "search-key", "search-header"].contains name.trimAscii.toString && value != "" && text.contains value then
          throw (.userError "this text has a secret from tools.config in it")
  return text

def AI.load (file : String) : IO AI := do
  let fields ← readConfig file
  if (fields.filter (·.1 = "url")).length > 1 then
    throw (.userError s!"{file}: more than one AI is switched on. Put -- in front of the others")
  let (some url, some model) := (fields.lookup "url", fields.lookup "model")
    | throw (.userError s!"{file}: no AI is switched on. Remove the -- in front of its url, model and key")
  return { url, model, key := fields.lookup "key" }

-- Claude and most other AIs take the same question, but differ in the headers and in where the answer is.
def AI.isClaude (ai : AI) : Bool := ai.url.endsWith "/v1/messages"

-- What we send. `cap` is the most tokens the AI may write, and the AI's own server enforces it.
def AI.request (ai : AI) (question : String) (cap : Nat) : Json :=
  let limit := if ai.url.startsWith "https://api.openai.com/" then "max_completion_tokens" else "max_tokens"
  let message := Json.mkObj [("role", "user"), ("content", toJson question)]
  Json.mkObj [("model", toJson ai.model), (limit, toJson cap), ("messages", Json.arr #[message])]

def AI.headers (ai : AI) (key : Option String) : List String :=
  "content-type: application/json" ::
    if ai.isClaude then "anthropic-version: 2026-10-21" :: (key.map (s!"x-api-key: {·}")).toList
    else (key.map (s!"authorization: Bearer {·}")).toList

-- Find the answer in what came back. An answer that was refused or cut short is an error, not an answer.
def AI.answer (ai : AI) (reply : Json) : Except String String := do
  if let .ok problem := reply.getObjVal? "error" then throw problem.compress
  if ai.isClaude then
    let reason ← reply.getObjValAs? String "stop_reason"
    unless reason = "end_turn" do throw s!"the AI stopped early: {reason}"
    let parts ← (← reply.getObjVal? "content").getArr?
    return String.join (parts.toList.filterMap fun p => (p.getObjValAs? String "text").toOption)
  else
    let choice ← (← reply.getObjVal? "choices").getArrVal? 0
    let reason ← choice.getObjValAs? String "finish_reason"
    unless reason = "stop" do throw s!"the AI stopped early: {reason}"
    (← choice.getObjVal? "message").getObjValAs? String "content"

-- Ask through Claude Code, a program on your computer that is signed in with your Claude account.
-- It gets no tools and no settings, so all it can do is answer. An answer over the cap is refused.
def AI.askClaudeCode (ai : AI) (question : String) (cap : Nat) : IO String := do
  let run := IO.Process.output
    { cmd := "claude"
      args := #["--print", "--model", ai.model, "--output-format", "json", "--tools", "", "--safe-mode",
        "--strict-mcp-config", "--no-session-persistence", "--system-prompt", "Answer the question."]
      -- Without a key, Claude Code uses the account you signed in with.
      env := #[("CLAUDE_CODE_MAX_OUTPUT_TOKENS", some (toString cap)), ("ANTHROPIC_API_KEY", none)] }
    (some question)
  let out ← try run catch _ => throw (.userError "Claude Code is not installed, or it can't be found")
  let answer : Except String String := do
    let reply ← Json.parse out.stdout
    let result ← reply.getObjValAs? String "result"
    if ← reply.getObjValAs? Bool "is_error" then throw result
    let reason ← reply.getObjValAs? String "stop_reason"
    unless reason = "end_turn" do throw s!"the AI stopped early: {reason}"
    let used ← (← reply.getObjVal? "usage").getObjValAs? Nat "output_tokens"
    if used > cap then throw s!"the answer took {used} tokens, and the cap is {cap}"
    return result
  match answer with
  | .ok answer => return answer.trimAscii.toString
  | .error message => throw (.userError s!"{message} {out.stderr}")

-- Ask the AI a question. Lean can't make a secure connection yet, so `curl` does that part.
def AI.ask (ai : AI) (question : String) (cap : Nat) : IO String := do
  let question ← noSecrets question
  if ai.url = "claude-code" then return ← ai.askClaudeCode question cap
  let key ← match ai.key with
    | none => pure none
    | some name => match ← IO.getEnv name with
      | some key => pure (some key)
      | none =>
        -- A real key has small letters. Never print it.
        if name.any Char.isLower then throw (.userError "`key` must be the name of a variable, not the key itself")
        else throw (.userError s!"no key found. Run this first, with your key: export {name}=...")
  -- The key and the question go in through curl's input, so other programs on the computer can't see them.
  let quote (s : String) := "\"" ++ (s.replace "\\" "\\\\").replace "\"" "\\\"" ++ "\""
  let config := [s!"url = {quote ai.url}", s!"data-raw = {quote (ai.request question cap).compress}"]
    ++ (ai.headers key).map (s!"header = {quote ·}")
  let out ← IO.Process.output
    { cmd := "curl", args := #["--silent", "--show-error", "--max-time", "300", "--config", "-"] }
    (some ("\n".intercalate config ++ "\n"))
  unless out.exitCode = 0 do throw (.userError out.stderr)
  match Json.parse out.stdout >>= ai.answer with
  | .ok answer => return answer.trimAscii.toString
  | .error message => throw (.userError message)

end mitra
