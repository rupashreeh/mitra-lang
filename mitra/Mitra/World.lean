/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- Connects a program to the world: the tools, the AI and the owner.
import Mitra.Run
import Mitra.Parser
import Mitra.Check
import Mitra.AI
import Mitra.Tools
import Std.Sync.Mutex

namespace mitra

def Val.show : Val → String
  | .unit => "()"
  | .bool b => toString b
  | .num n => toString n
  | .text s => s!"\"{s}\""
  | .pair v w => s!"({v.show}, {w.show})"
  | .none => "nothing"
  | .some v => v.show
  | .address n => s!"agent {n}"
  | .checked _ _ v => v.show
  | .verified _ v => v.show

-- Turn what a person typed into a value of the type `t`. `none` if it doesn't fit.
def Ty.read (t : Ty) (s : String) : Val := match t with
  | .unit => .some .unit
  | .text => .some (.text s)
  | .num => match s.toNat? with | some n => .some (.num n) | none => .none
  | .bool =>
    if s = "yes" || s = "true" then .some (.bool true)
    else if s = "no" || s = "false" then .some (.bool false)
    else .none
  | _ => .none

-- Ask the AI for an answer of type `t`. If the AI fails, or its answer doesn't fit, there is no answer.
-- `cap` pays for the question and the answer. A token is at least one byte, so the question
-- can't be more tokens than its bytes, and the AI may write only what is left.
def AI.think (ai : AI) (t : Ty) (v : Val) (cap : Nat) : IO Val := do
  let form := match t with
    | .num => "\n\nAnswer with one whole number in digits and nothing else."
    | .bool => "\n\nAnswer with yes or no, in small letters, and nothing else."
    | _ => ""
  let question := v.show ++ form
  let size := question.utf8ByteSize
  if cap ≤ size then
    IO.println s!"the question may take {size} tokens, and the cap is {cap}"
    return .none
  try return t.read (← ai.ask question (cap - size))
  catch e => IO.println s!"the AI failed: {e}"; return .none

-- How to run a program: the budget, and what each tool really does. A tool takes a value and gives one back.
structure Settings where
  budget : Nat := 0
  tools : List (String × (Val → IO Val)) := []

-- Answers for the AI, the tools and the owner. If a tool isn't in the settings, you type its answer.
-- Type `stop!` at any question to stop every agent at once.
def terminal (P : Program) (settings : Settings) (ai : Option AI) (lock : Std.Mutex Unit) (stopped : IO.Ref Bool) (i : Nat) (q : Ask) : IO Val := do
  -- The AI is asked outside the lock, so that agents can think at the same time.
  if let (some ai, .think t d cap) := (ai, q) then
    if ← stopped.get then return .none
    let answer ← ai.think t d.val cap
    IO.println s!"[agent {i}] asked the AI {d.val.show}. Its answer: {answer.show}"
    return answer
  lock.atomically do
  if ← stopped.get then return .none
  let ask (question : String) : IO String := do
    IO.print question
    (← IO.getStdout).flush
    let answer := (← (← IO.getStdin).getLine).trimAscii.toString
    if answer = "stop!" then stopped.set true
    return answer
  let useTool (t : String) (d : Data) : IO Val := do
    let real := readyTools.map (fun (tool, run) => (tool.name, run)) ++ settings.tools
    if let some run := real.lookup t then
      IO.println s!"[agent {i}] {t} {d.val.show}"
      -- If the tool fails, there is no answer.
      try return .some (← run d.val) catch e => IO.println s!"{t} failed: {e}"; return .none
    let output := ((P.tools.find? (·.name = t)).map (·.output)).getD .unit
    if output = .unit then
      IO.println s!"[agent {i}] {t} {d.val.show}"
      return .some .unit
    return output.read (← ask s!"[agent {i}] {t} {d.val.show}. Its answer: ")
  match q with
  | .think t d _ => return t.read (← ask s!"[agent {i}] asks the AI {d.val.show}. Its answer: ")
  | .use t d => useTool t d
  | .approve t d =>
    if (← ask s!"[agent {i}] wants to use {t} {d.val.show}. Allow it? yes/no: ") = "yes" then useTool t d
    else return .none
  | .offPlan g s d =>
    IO.println s!"[agent {i}] wants to {s.show} {d.val.show}. This isn't in its plan for \"{g.words}\"."
    return .some (.bool ((← ask "Allow it this once? yes/no: ") = "yes"))
  | .giveUp => IO.println s!"[agent {i}] gave up"; return .none
  | _ => return .none

-- Read the program in `file`, add the ready tools it uses, and check it.
def load (file : String) : IO Program := do
  match parse (← IO.FS.readFile file) >>= Program.addTools with
  | .error message => throw (.userError s!"{file}, {message}")
  | .ok P => match P.check with
    | .error message => throw (.userError s!"{file} is not safe to run. {message}")
    | .ok () => return P

-- Run the program in `file`.
def run (file : String) (settings : Settings) : IO Unit := do
  let P ← load file
  -- Without a config file, you are the AI.
  let ai ← if ← System.FilePath.pathExists "mitra.config" then some <$> AI.load "mitra.config" else pure none
  let stopped ← IO.mkRef false
  let team ← P.run (terminal P settings ai (← Std.Mutex.new ()) stopped) settings.budget stopped.get
  let how := if ← stopped.get then "stopped by the owner" else "finished"
  IO.println s!"{how}, spent {team.spent} of {settings.budget}"

end mitra
