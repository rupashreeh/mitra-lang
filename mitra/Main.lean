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

-- Turn what a person typed into a value of the type `t`. `none` if it doesn't fit.
def Ty.read (t : Ty) (s : String) : Val := match t with
  | .unit => .some .unit
  | .text => .some (.text s)
  | .num => match s.toNat? with | some n => .some (.num n) | none => .none
  | .bool => .some (.bool (s = "yes" || s = "true"))
  | _ => .none

-- For now, you are the AI, the tools and the owner. Mitra asks, and you type the answers.
def terminal (P : Program) (lock : Std.Mutex Unit) (i : Nat) (q : Ask) : IO Val := lock.atomically do
  let ask (question : String) : IO String := do
    IO.print question
    (← IO.getStdout).flush
    return (← (← IO.getStdin).getLine).trimAscii.toString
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
  | _ => return .none

end mitra

def main (args : List String) : IO UInt32 := do
  let file :: rest := args | IO.eprintln "which file?"; return 1
  let budget := (rest.head?.bind String.toNat?).getD 0
  match mitra.parse (← IO.FS.readFile file) with
  | .error message => IO.eprintln s!"{file}, {message}"; return 1
  | .ok P =>
    let team ← P.run (mitra.terminal P (← Std.Mutex.new ())) budget
    IO.println s!"finished, spent {team.spent} of {budget}"
    return 0
