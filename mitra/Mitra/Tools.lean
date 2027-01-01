/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- The tools that come with Mitra. A program only names them after `uses`.
import Mitra.Program
import Mitra.AI
import Std.Time

namespace mitra

-- tool readFile(Text) -> Text returns untrusted private
-- tool readPublicFile(Text) -> Text returns untrusted
def readFile : Val → IO Val
  | .text path => return .text (← noSecrets (← IO.FS.readFile path))
  | _ => throw (.userError "readFile needs the name of a file")

-- tool writeFile(Text, Text) accepts clean       it replaces what was in the file
def writeFile : Val → IO Val
  | .pair (.text path) (.text s) => do IO.FS.writeFile path s; return .unit
  | _ => throw (.userError "writeFile needs the name of a file and a text")

-- A password, key or secret address from tools.config. That file stays on your computer.
def secret (field : String) : IO String := do
  let some value := (← readConfig "tools.config").lookup field
    | throw (.userError s!"`{field}` is not switched on in tools.config")
  return value

-- Ask `curl` to use the internet. `settings` go in through its input, so other programs on the computer can't see them.
def curl (args : List String) (settings : List (String × String)) : IO String := do
  let quote (s : String) := ((s.replace "\\" "\\\\").replace "\"" "\\\"").replace "\n" "\\n"
  let out ← IO.Process.output
    { cmd := "curl", args := #["--silent", "--show-error", "--fail", "--globoff", "--max-time", "60"] ++ args.toArray ++ #["--config", "-"] }
    (some (String.join (settings.map fun (name, value) => s!"{name} = \"{quote value}\"\n")))
  unless out.exitCode = 0 do throw (.userError out.stderr)
  return out.stdout

-- tool fetchPage(Text) -> Text returns untrusted
def fetchPage : Val → IO Val
  | .text url => return .text (← curl ["--location", "--proto", "=http,https", "--max-filesize", "1000000"] [("url", url)])
  | _ => throw (.userError "fetchPage needs the address of a page")

-- Write `words` so that they can be part of a web address: "a b" is "a%20b".
def inAddress (words : String) : String :=
  let digit (n : Nat) := (String.ofList (Nat.toDigits 16 n)).toUpper
  String.join (words.toUTF8.toList.map fun b =>
    let c := Char.ofNat b.toNat
    if b < 128 && c.isAlphanum then c.toString else s!"%{digit (b.toNat / 16)}{digit (b.toNat % 16)}")

-- Each search service has its own names for the same things. `place` says where its list of results is, such as web.results.
def searchResults (reply : Lean.Json) (place : String) : List String :=
  let list := (place.splitOn ".").foldlM (fun part name => part.getObjVal? name) reply >>= (·.getArr?)
  ((list.toOption.getD #[]).toList.take 5).filterMap fun r =>
    let field (names : List String) := names.findSome? fun n => (r.getObjValAs? String n).toOption
    return s!"{← field ["title"]}\n{← field ["url", "link"]}\n{(field ["description", "snippet", "content"]).getD ""}\n"

-- tool searchWeb(Text) -> Text returns untrusted       the first five results: title, address and a short text
def searchWeb : Val → IO Val
  | .text words => do
    let fields ← readConfig "tools.config"
    if (fields.filter (·.1 = "search")).length > 1 then throw (.userError "more than one search is switched on in tools.config")
    let (some address, some place) := (fields.lookup "search", fields.lookup "search-results")
      | throw (.userError "no search is switched on in tools.config")
    let key ← if (fields.lookup "search-key").isSome then secret "search-key" else pure ""
    -- The key goes in first, so that words such as {key} can't bring it out.
    let address := (address.replace "{key}" key).replace "{words}" (inAddress words)
    let header := (fields.lookup "search-header").map fun h => ("header", h.replace "{key}" key)
    let reply ← curl [] (("url", address) :: header.toList)
    let reply ← IO.ofExcept ((Lean.Json.parse reply).mapError fun _ => IO.userError "the search did not answer in JSON")
    return .text ("\n".intercalate (searchResults reply place))
  | _ => throw (.userError "searchWeb needs the words to search for")

-- tool sendEmail(Text, Text) accepts clean       an address and a message
def sendEmail : Val → IO Val
  | .pair (.text address) (.text message) => do
    -- One plain address, so that nobody can hide a second one in it.
    unless (address.splitOn "@").length = 2 && address.toList.all (fun c => c.isAlphanum || "@.-_+".contains c) do
      throw (.userError s!"{address} is not an email address")
    let fields ← readConfig "tools.config"
    let (some server, some sender) := (fields.lookup "mail", fields.lookup "from")
      | throw (.userError "no email account is switched on in tools.config")
    let password ← secret "password"
    IO.FS.withTempFile fun file path => do
      file.putStr s!"From: {sender}\nTo: {address}\nSubject: A message from {sender}\nMIME-Version: 1.0\nContent-Type: text/plain; charset=utf-8\n\n{message}\n"
      file.flush
      let _ ← curl ["--ssl-reqd", "--crlf", "--mail-from", sender, "--mail-rcpt", address, "--upload-file", path.toString]
        [("url", server ++ "/mitra"), ("user", s!"{sender}:{password}")]
      return .unit
  | _ => throw (.userError "sendEmail needs an address and a message")

-- 20270105T033000Z is 2027-01-05 09:00 in India. A time with no Z stays as it is, and a whole day has no time.
def calendarTime (here : Std.Time.TimeZone.ZoneRules) (t : String) : String :=
  let part (i n : Nat) := String.ofList ((t.toList.drop i).take n)
  let day := s!"{part 0 4}-{part 4 2}-{part 6 2}"
  if t.length < 15 then day else
  match t.endsWith "Z", Std.Time.PlainDateTime.parse s!"{day}T{part 9 2}:{part 11 2}:{part 13 2}" with
  | true, .ok time => (Std.Time.DateTime.ofTimestamp (time.toTimestampWithZone .UTC) here).format "uuuu-MM-dd HH:mm"
  | _, _ => s!"{day} {part 9 2}:{part 11 2}"

-- The events that are not over on the day `today`, one on each line, in order.
-- An event that repeats is on one line, with its rule, such as FREQ=WEEKLY;BYDAY=MO.
def calendarEvents (here : Std.Time.TimeZone.ZoneRules) (today calendar : String) : String :=
  -- A long line goes on after a new line and a space.
  let calendar := ((calendar.replace "\r" "").replace "\n " "").replace "\n\t" ""
  let events := ((calendar.splitOn "\nBEGIN:VEVENT\n").drop 1).filterMap fun event =>
    let lines := (((event.splitOn "\nEND:VEVENT").headD "").splitOn "\nBEGIN:VALARM").headD "" |>.splitOn "\n"
    let all (name : String) := lines.filter fun l => l.startsWith (name ++ ":") || l.startsWith (name ++ ";")
    let field (name : String) := (all name).head?.map fun l => ":".intercalate ((l.splitOn ":").drop 1)
    let text (name : String) := (((field name).getD "").replace "\\n" " ").replace "\\" ""
    let time (name : String) := (field name).map (calendarTime here)
    let start := (time "DTSTART").getD ""
    let zone := match ((((all "DTSTART").headD "").splitOn ":").headD "").splitOn "TZID=" with
      | [_, zone] => s!" ({zone})"
      | _ => ""
    let rule := (field "RRULE").getD ""
    let part (name : String) := (rule.splitOn ";").findSome? fun p => if p.startsWith name then some (p.drop name.length).toString else none
    -- A rule can end on a day (UNTIL), or after some number of times (COUNT). For COUNT we use the latest day it can end.
    let goesOn := rule != "" && match part "UNTIL=", (part "COUNT=").bind (·.toNat?), Std.Time.PlainDate.parse (start.take 10).toString with
      | some last, _, _ => today ≤ calendarTime here last
      | _, some count, .ok first =>
        let days := match part "FREQ=" with | some "DAILY" => 1 | some "WEEKLY" => 7 | some "MONTHLY" => 31 | _ => 366
        today ≤ (first.addDays (.ofNat (count * days * ((part "INTERVAL=").bind (·.toNat?)).getD 1))).format "uuuu-MM-dd"
      | _, _, _ => true
    if text "STATUS" = "CANCELLED" || !(today ≤ start || (time "DTEND").any (today < ·) || goesOn) then none else
    let place := if text "LOCATION" = "" then "" else s!", at {text "LOCATION"}"
    let repeats := if rule = "" then "" else s!", repeats {rule}"
    let except := String.join ((all "EXDATE").map fun l => s!", not on {calendarTime here ((l.splitOn ":").getLastD "")}")
    let moved := match time "RECURRENCE-ID" with | some old => s!", instead of {old}" | none => ""
    some s!"{start}{zone}  {text "SUMMARY"}{place}{repeats}{except}{moved}"
  "\n".intercalate (events.mergeSort (· ≤ ·))

-- tool readCalendar() -> Text returns untrusted private       it can only read, never change anything
def readCalendar : Val → IO Val := fun _ => do
  let calendar ← curl ["--location", "--proto", "=https"] [("url", ← secret "calendar")]
  let today := (← Std.Time.PlainDateTime.now).format "uuuu-MM-dd"
  return .text (calendarEvents (← Std.Time.Database.defaultGetLocalZoneRules) today calendar)

-- Each tool, with its labels and what it does.
def readyTools : List (Tool × (Val → IO Val)) :=
  [({ name := "readFile", input := .text, output := .text, returns := .both }, readFile),
   ({ name := "readPublicFile", input := .text, output := .text, returns := .untrustedOnly }, readFile),
   ({ name := "writeFile", input := .pair .text .text }, writeFile),
   ({ name := "fetchPage", input := .text, output := .text, returns := .untrustedOnly }, fetchPage),
   ({ name := "searchWeb", input := .text, output := .text, returns := .untrustedOnly }, searchWeb),
   ({ name := "readCalendar", input := .unit, output := .text, returns := .both }, readCalendar),
   ({ name := "sendEmail", input := .pair .text .text }, sendEmail)]

-- What is inside, without the record that it was checked. This is what a real tool gets.
def Val.plain : Val → Val
  | .pair v w => .pair v.plain w.plain
  | .checked _ _ v | .verified _ v => v.plain
  | v => v

def Program.plain (P : Program) : Ty → Ty
  | .pair a b => .pair (P.plain a) (P.plain b)
  | .checked p => ((P.inputs p).map inputType).getD (.checked p)
  | .verified q => (((P.reviews.find? (·.name = q)).bind (P.inputs ·.rule)).map inputType).getD (.verified q)
  | t => t

-- Add the ready tools that the program uses.
-- A program may ask for a check, as in `tool sendEmail(checked myDoctor, Text)`, but it can't change the labels.
def Program.addTools (P : Program) : Except String Program := do
  let ready := readyTools.map (·.1)
  for t in P.tools do
    if let some r := ready.find? (·.name = t.name) then
      unless P.plain t.input = r.input && t.output = r.output && t.accepts = r.accepts && t.returns = r.returns do
        throw s!"{t.name} comes with Mitra. Its `tool` line may only add a check. Change it, remove it, or choose another name"
  let used := ready.filter fun r => P.agents.any (·.uses.contains r.name) && !P.tools.any (·.name = r.name)
  return { P with tools := P.tools ++ used }

end mitra
