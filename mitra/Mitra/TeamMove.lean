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

-- Tell agent `j` to stop, and all its helpers, and theirs. A supervisor always comes before its helpers.
def Team.stop (T : Team) (j : Nat) : Team :=
  { T with agents := T.agents.foldl (init := []) fun before B =>
      let told := before.length = j || B.parent.any fun p => before[p]?.any (·.stopping)
      before ++ [{ B with stopping := B.stopping || told }] }

-- Take the oldest message from the queue, and start its handler. A stopping agent takes none.
def Running.takeMessage (A : Running) : Option Running :=
  if A.stopping then none else match A.queue with
  | [] => none
  | m :: rest => (A.agent.handlers.find? (·.name = m.handler)).map fun h =>
    { A with
      expr := (h.body.fill h.param m.data).fill "sender" ⟨.address m.sender, m.reason⟩
      reason := m.reason
      goal := none          -- a promise is for one message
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
  | .stop ⟨.address j, _⟩ =>
    let T' := T.change i (go .unit .clean)
    -- Only its own supervisor can stop an agent.
    .team (if T.agents[j]?.any (·.parent = some i) then T'.stop j else T')
  | .stop _ => .stuck
  | .giveUp => match A.parent with
    -- `main` has no supervisor, so the owner is told.
    | none => .outside .giveUp fun _ T => T.change i (go .unit .clean)
    -- Its supervisor gets the message `failed`, with the address of the agent that gave up.
    | some p => .team ((T.change i (go .unit .clean)).change p fun S =>
        { S with queue := S.queue ++ [⟨failed A.agent.name, ⟨.address i, A.reason⟩, i, A.reason⟩] })
  | .test p d => match P.rules.find? (·.name = p) with
    | none => .stuck
    -- This is the only place where a checked value is made.
    | some p => .team (T.change i (go (if p.passes d.val then .some (.checked p.name i d.val) else .none) d.label))
  | .verify q d =>
    let (a, w) := match d.val with | .pair a w => (a, w) | a => (a, .unit)
    match a, P.reviews.find? (·.name = q) with
    | .checked p who v, some q => match P.inputs p with
      | none => .stuck
      -- This is the only place where a verified value is made. Nobody can review their own answer or work.
      | some params => .team (T.change i
          (go (if who ≠ i && q.passes params v w then .some (.verified q.name v) else .none) d.label))
    | _, _ => .stuck
  | .commit g => match P.goals.find? (·.name = g) with
    | none => .stuck
    | some g => .team (T.change i fun A => { go .unit .clean 0 A with goal := some g, steps := [], exceptions := 0 })
  | .reflect g =>
    -- Only Mitra writes the record, and only when the whole plan is done.
    let record := Val.pair (.num A.exceptions) (.text (", ".intercalate (A.steps.map Action.show)))
    let complete := A.goal.any fun G => G.name = g && G.plan.isEmpty
    .team (T.change i (go (if complete then .some (.checked g i record) else .none) .clean))
  | .offPlan .. => .stuck
  | .spawn n d b => match P.agents.find? (·.name = n) with
    | none => .stuck
    | some B =>
      if b ≤ A.budget then
        let T := T.change i (go (.some (.address T.agents.length)) .clean b)
        .team { T with agents := T.agents ++ [{ B.start (out d) A.reason b with parent := i, stopping := A.stopping }] }
      else .team (T.change i (go .none .clean))
  | .think t d n =>
    if n ≤ A.budget then
      .outside (.think t (out d) n) fun v T =>
        { T.change i (go (if v.hasTy (.option t) then v else .none) d.label n) with spent := T.spent + n }
    else .team (T.change i (go .none d.label))
  | .use t d => useTool t d (.use t (out d))
  | .approve t d => useTool t d (.approve t (out d))

-- The same, but first compare `q` with the plan.
def Team.askOnPlan (P : Program) (T : Team) (i : Nat) (A : Running) (q : Ask) (next : Data → Expr) : Result :=
  match q.action, A.goal with
  | none, _ => T.ask P i A q next
  | some (s, d), goal =>
    -- Cross `s` off the plan, but only if it worked.
    let crossOff (g : Goal) (worked : Bool) (T : Team) := if !worked then T else T.change i fun A =>
      { A with goal := some { g with plan := g.plan.tail }, steps := A.steps ++ [s] }
    match goal.filter (·.plan.head? = some s) with
    | some g => match T.ask P i A q next with     -- it is the next step of the plan, so cross it off
      | .team T' => .team (crossOff g (s matches .send _ || T.agents.length < T'.agents.length) T')
      | .outside q answer => .outside q fun v T => crossOff g (v matches .some _) (answer v T)
      | result => result
    | none =>
      if T.refused.contains s then
        .team (T.change i ({ · with expr := .giveUp }))         -- the owner said no to this, so its work ends
      else match goal, s with
        | none, _ | some { plan := [], .. }, .send _ => T.ask P i A q next    -- no promise, or done and reporting
        | some g, _ => .outside (.offPlan g s d) fun v T =>
          -- After a yes, `s` is the next step of the plan. After a no, it is refused.
          if v = .some (.bool true) then T.change i fun A =>
            { A with goal := some { g with plan := s :: g.plan }, exceptions := A.exceptions + 1 }
          else { T with refused := s :: T.refused }

-- One move of the agent at address `i`.
def Team.move (P : Program) (T : Team) (i : Nat) : Result :=
  match T.agents[i]? with
  | none => .stuck
  | some A => match A.expr.move with
    | .done _ => match A.takeMessage with
      | some A => .team (T.change i fun _ => A)
      | none => match A.stopping, A.parent, A.budget with
        -- It has stopped. What is left of its budget goes back to its supervisor.
        | true, some p, n + 1 => .team ((T.change i ({ · with budget := 0 })).change p fun S =>
            { S with budget := S.budget + n + 1 })
        | _, _, _ => .waiting
    | .step why e => .team (T.change i fun A => { A with expr := e, reason := A.reason.join why })
    | .ask q next => T.askOnPlan P i A q next
    | .stuck => .stuck

end mitra
