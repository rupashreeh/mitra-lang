/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- Runs a .mitra file:   lake env lean --run Main.lean examples/greet.mitra 10
import Mitra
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

-- For now, you are the AI, the tools and the owner. Mitra asks, and you type the answers.
-- Type `stop!` at any question to stop every agent at once.
def terminal (P : Program) (lock : Std.Mutex Unit) (stopped : IO.Ref Bool) (i : Nat) (q : Ask) : IO Val :=
    lock.atomically do
  if ← stopped.get then return .none
  let ask (question : String) : IO String := do
    IO.print question
    (← IO.getStdout).flush
    let answer := (← (← IO.getStdin).getLine).trimAscii.toString
    if answer = "stop!" then stopped.set true
    return answer
  let useTool (t : String) (d : Data) : IO Val := do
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

end mitra

def main (args : List String) : IO UInt32 := do
  -- `prove file` writes the proof file instead of running the program.
  let (prove, args) := match args with | "prove" :: rest => (true, rest) | _ => (false, args)
  let file :: rest := args | IO.eprintln "which file?"; return 1
  let budget := (rest.head?.bind String.toNat?).getD 0
  match mitra.parse (← IO.FS.readFile file) with
  | .error message => IO.eprintln s!"{file}, {message}"; return 1
  | .ok P =>
    if let .error message := P.check then
      IO.eprintln s!"{file} is not safe to run. {message}"; return 1
    if prove then
      let out := (System.FilePath.mk file).withExtension "proof.lean"
      IO.FS.writeFile out (P.proof file)
      IO.println s!"wrote {out}. Lean checks it with: lake env lean {out}"
      return 0
    let stopped ← IO.mkRef false
    let team ← P.run (mitra.terminal P (← Std.Mutex.new ()) stopped) budget stopped.get
    let how := if ← stopped.get then "stopped by the owner" else "finished"
    IO.println s!"{how}, spent {team.spent} of {budget}"
    return 0
