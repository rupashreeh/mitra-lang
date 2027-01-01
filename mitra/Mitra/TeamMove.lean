/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- One move of the whole team.
import Mitra.Team

namespace mitra

inductive Result where
  | team (T : Team)                              -- the team after the move
  | outside (q : Ask) (next : Val → Team → Team) -- ask the AI, a tool or the owner. The others can
                                                 -- move meanwhile. `next` puts the answer in the team
  | waiting                                      -- nothing to do until a message comes
  | stuck                                        -- makes no sense; the checker prevents it

-- Change only the agent at address `i`.
def Team.change (T : Team) (i : Nat) (f : Running → Running) : Team :=
  { T with agents := T.agents.modify i f }

-- Take the oldest message from the queue, and start its handler.
def Running.takeMessage (A : Running) : Option Running :=
  match A.queue with
  | [] => none
  | m :: rest => (A.agent.handlers.find? (·.name = m.handler)).map fun h =>
    { A with
      expr := (h.body.fill h.param m.data).fill "sender" ⟨.address m.sender, m.reason⟩
      reason := m.reason
      queue := rest }

-- Agent `A`, at address `i`, asks for `q`.
def Team.ask (P : Program) (T : Team) (i : Nat) (A : Running) (q : Ask) (next : Data → Expr) : Result :=
  -- Go on with the answer `v`, after paying `cost`. The answer's label is at least `A`'s reason.
  let go (v : Val) (l : Label) (cost : Nat := 0) (A' : Running) : Running :=
    { A' with expr := next ⟨v, A.reason.join l⟩, budget := A'.budget - cost }
  -- What `A` hands over also depends on its reason.
  let out (d : Data) : Data := { d with label := A.reason.join d.label }
  let useTool (t : String) (d : Data) (q : Ask) : Result :=
    match P.tools.find? (·.name = t) with
    | none => .stuck
    | some t => .outside q fun v T =>
      T.change i (go (if v.hasTy (.option t.output) then v else .none) (t.returns.join d.label))
  match q with
  | .self => .team (T.change i (go (.address i) .clean))
  | .send h m ⟨.address j, l⟩ =>
    let why := A.reason.join l
    let m := { m with label := why.join m.label }
    .team ((T.change i (go .unit .clean)).change j fun B =>
      { B with queue := B.queue ++ [⟨h, m, i, why⟩] })
  | .send .. => .stuck
  | .spawn n d b => match P.agents.find? (·.name = n) with
    | none => .stuck
    | some B =>
      if b ≤ A.budget then
        let T := T.change i (go (.some (.address T.agents.length)) .clean b)
        .team { T with agents := T.agents ++ [B.start (out d) A.reason b] }
      else .team (T.change i (go .none .clean))
  | .think t d n =>
    if n ≤ A.budget then
      .outside (.think t (out d) n) fun v T =>
        { T.change i (go (if v.hasTy (.option t) then v else .none) d.label n) with spent := T.spent + n }
    else .team (T.change i (go .none d.label))
  | .use t d => useTool t d (.use t (out d))
  | .approve t d => useTool t d (.approve t (out d))

-- One move of the agent at address `i`.
def Team.move (P : Program) (T : Team) (i : Nat) : Result :=
  match T.agents[i]? with
  | none => .stuck
  | some A => match A.expr.move with
    | .done _ => match A.takeMessage with
      | none => .waiting
      | some A => .team (T.change i fun _ => A)
    | .step why e => .team (T.change i fun A => { A with expr := e, reason := A.reason.join why })
    | .ask q next => T.ask P i A q next
    | .stuck => .stuck

end mitra
