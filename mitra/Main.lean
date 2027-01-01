/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- The `mitra` command.
import Mitra

open mitra

def help := "mitra run FILE BUDGET    run a program. The budget is in tokens
mitra plan FILE          let the AI write the steps, for you to read
mitra prove FILE         write the proof that the program keeps its promises"

def command : List String → IO Unit
  | ["run", file] => run file {}
  | ["run", file, budget] => match budget.toNat? with
    | some budget => run file { budget }
    | none => throw (.userError s!"the budget must be a number, not {budget}")
  | ["plan", file] => writePlan file
  | ["prove", file] => do
    let out := (System.FilePath.mk file).withExtension "proof.lean"
    IO.FS.writeFile out ((← load file).proof file)
    IO.println s!"wrote {out}. Lean checks it with: lake env lean {out}"
  | _ => IO.println help

-- If something goes wrong, say what, and tell the Terminal that it failed.
def main (words : List String) : IO UInt32 := do
  try command words; return 0
  catch e => IO.eprintln e; return 1
