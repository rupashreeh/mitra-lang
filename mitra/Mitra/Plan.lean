/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- Plans. The AI writes the steps, Mitra checks them, and saves them in a file to read before you run it.
import Mitra.World

namespace mitra

-- `plan "task" cap n`, alone on its line
def planLine (line : String) : Option (String × Nat) :=
  match lex 1 line.toList with
  | .ok [(.word "plan", _), (.text task, _), (.word "cap", _), (.num cap, _)] => some (task, cap)
  | _ => none

-- The steps may not close the agent they are in. So they can't add a tool, or change what the AI may see.
def staysInside (steps : String) : Except String Unit := do
  let mut depth := 0
  for (t, _) in (← lex 1 steps.toList) do
    if t == .sym "{" then depth := depth + 1
    if t == .sym "}" then
      if depth = 0 then throw "there is a } without a {"
      depth := depth - 1
  unless depth = 0 do throw "a { is never closed"

def Tool.line (t : Tool) : String :=
  let input := match t.input with | .unit => "()" | .pair .. => t.input.show | _ => s!"({t.input.show})"
  s!"{t.name}{input} -> {t.output.show}   accepts {t.accepts.show}   returns {t.returns.show}"

-- What the AI is told. It sees only what the programmer wrote.
def planQuestion (source : String) (P : Program) (mistake : String) : String :=
  s!"Below is a program in the language Mitra. Write the steps that replace its line `plan`, so that they do the task.
Answer with the steps only, one on each line, with no explanation and no code fence.

The steps you can write:
let x = use tool(a, b) else stop
let x = think[Text](\"what to do\", a) cap 1000 else stop
use tool(a)
approve use tool(a)
if x \{ steps } else \{ steps }

`think` asks an AI, and gives a Text, a Number or a Bool. `if` needs a Bool.
A value is a name from a `let`, a number, or a text in double quotes on one line. Use each name for one `let` only.
Data keeps its labels, untrusted and private, also after `think`. A tool takes only the labels it accepts.
For anything else, write `approve use`, and the owner is asked.
Use only the tools after `uses`:
{"\n".intercalate (P.tools.map Tool.line)}

The program:
{source}
{if mistake = "" then "" else s!"\nYour last steps had a mistake: {mistake}\n"}"

-- Let the AI write the plan of the program in `file`, and save it once the checker accepts it. Nothing runs.
-- The AI has three tries, and `cap` pays for all of them.
def writePlan (file : String) : IO Unit := do
  let lines := (← IO.FS.lines file).toList
  let [(task, cap)] := lines.filterMap planLine
    | throw (.userError s!"{file} needs one line: plan \"what to do\" cap 15000")
  let source := "\n".intercalate lines
  let P ← IO.ofExcept <| (parse ("\n".intercalate (lines.filter fun l => (planLine l).isNone)) >>= Program.addTools).mapError IO.userError
  let ai ← AI.load "mitra.config"
  let mut mistake := ""
  for _ in [1, 2, 3] do
    let question := planQuestion source P mistake
    let size := question.utf8ByteSize
    if cap / 3 ≤ size then throw (.userError s!"the question may take {size} tokens, so the plan needs a cap above {3 * size}")
    IO.println s!"The AI is planning: {task}"
    let steps ← ai.ask question (cap / 3 - size)
    let indented := "\n".intercalate ((steps.splitOn "\n").map ("  " ++ ·))
    let plan := "\n".intercalate (lines.map fun l => if (planLine l).isSome then indented else l) ++ "\n"
    let accepted := do staysInside steps; (← parse plan >>= Program.addTools).check
    match accepted with
    | .error message =>
      mistake := message
      IO.println s!"Mitra refused its plan: {message}"
    | .ok () =>
      let out := (System.FilePath.mk file).withExtension "plan.mitra"
      IO.FS.writeFile out plan
      IO.println s!"Mitra accepted the plan, and wrote {out}. Read it before you run it:\n\n{plan}"
      return
  throw (.userError "the AI found no plan that Mitra accepts")

end mitra
