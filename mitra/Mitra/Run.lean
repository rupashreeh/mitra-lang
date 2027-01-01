/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- Runs a team. Each agent has its own thread.
import Mitra.TeamMove

namespace mitra

-- Is every agent waiting for a message? Then none will ever come, and the program is finished.
def Team.finished (P : Program) (T : Team) : Bool :=
  (List.range T.agents.length).all fun i => match T.move P i with
    | .waiting | .stuck => true
    | _ => false

-- The loop of the agent at address `i`. `outside` answers for the AI, the tools and the owner.
-- `stopped` says if the owner has stopped everything.
partial def runAgent (P : Program) (outside : Nat → Ask → IO Val) (stopped : IO Bool) (team : IO.Ref Team)
    (i : Nat) : IO Unit := do
  if ← stopped then return
  -- Make one move. No other agent can change the team during it.
  let (T, result) ← team.modifyGet fun T => match T.move P i with
    | .team T' => ((T, .team T'), T')
    | result => ((T, result), T)
  match result with
  | .team T' =>
    if T.agents.length < T'.agents.length then
      -- A new agent joined, so start its thread.
      let new ← IO.asTask (runAgent P outside stopped team T.agents.length) .dedicated
      runAgent P outside stopped team i
      IO.ofExcept new.get
    else runAgent P outside stopped team i
  | .outside q next =>
    let answer ← outside i q          -- the other agents go on during this
    team.modify (next answer)
    runAgent P outside stopped team i
  | .waiting =>
    unless T.finished P do
      IO.sleep 10
      runAgent P outside stopped team i
  | .stuck => IO.println s!"agent {i} is stuck"

-- Run a program from its agent `main`. Gives back the team as it was at the end.
def Program.run (P : Program) (outside : Nat → Ask → IO Val) (budget : Nat)
    (stopped : IO Bool := return false) : IO Team := do
  let some main := P.agents.find? (·.name = "main") | throw (.userError "there is no agent named main")
  let team ← IO.mkRef { agents := [main.start ⟨.unit, .clean⟩ .clean budget] }
  runAgent P outside stopped team 0
  team.get

end mitra
