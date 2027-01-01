/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- Every move of the team keeps every agent safe.
import Mitra.Safe

namespace mitra

/-! ## What stays true -/

def Team.names (T : Team) : Nat → Option String := fun i => T.agents[i]?.map (·.agent.name)

-- A waiting message fits the handler that it is for.
def Message.Ok (P : Program) (G : Val → Ty → Prop) (B : Agent) (m : Message) : Prop :=
  ∀ h, B.handlers.find? (·.name = m.handler) = some h →
    G m.data.val h.input ∧ m.data.label ≤ h.inputLabel ∧ m.reason ≤ h.why P B

-- A running agent is safe: `B` is its text in the program, and `d` is what it was started on.
def Running.Ok (P : Program) (H : History) (N : Nat → Option String) (A : Running) : Prop :=
  ∃ B d, P.agents.find? (·.name = B.name) = some B ∧ Good P H N d.val B.input ∧ d.label ≤ B.inputLabel ∧
    A.agent = (B.start d .clean 0).agent ∧
    (∃ t l κ, A.expr.Ok P B (Good P H N) .empty A.reason t l κ) ∧
    (∀ m ∈ A.queue, m.Ok P (Good P H N) B) ∧ (P.goals = [] → A.goal = none)

def Team.Ok (P : Program) (H : History) (T : Team) : Prop :=
  (∀ (i : Nat) (A : Running), T.agents[i]? = some A → A.Ok P H T.names) ∧ (P.goals = [] → T.refused = [])

theorem Running.Ok.grow (h : ∀ x ∈ H, x ∈ H') (n : ∀ i A, N i = some A → N' i = some A) {A : Running}
    (k : A.Ok P H N) : A.Ok P H' N' := by
  obtain ⟨B, d, f, g, l, a, ⟨t, l', κ, e⟩, q, o⟩ := k
  have r : A.reason ≤ A.reason := by grind
  exact ⟨B, d, f, g.grow h n, l, a, ⟨t, l', κ, e.grow (fun _ _ g => g.grow h n) r⟩,
    fun m i h' f' => by have := q m i h' f'; exact ⟨this.1.grow h n, this.2⟩, o⟩

@[simp] theorem change_get (T : Team) (i j : Nat) (f : Running → Running) :
    (T.change i f).agents[j]? = (T.agents[j]?).map fun A => if i = j then f A else A := by
  simp [Team.change, List.getElem?_modify]

theorem change_names (T : Team) (i : Nat) (f : Running → Running) (h : ∀ A, (f A).agent.name = A.agent.name) :
    (T.change i f).names = T.names := by
  funext j; simp only [Team.names, change_get, Option.map_map]; congr 1; funext A; simp only [Function.comp]; split <;> simp [h]

-- Changing one agent keeps the team safe, if the agent stays safe.
theorem Team.Ok.change {T : Team} (k : T.Ok P H) (n : ∀ A, (f A).agent.name = A.agent.name)
    (h : ∀ A, T.agents[i]? = some A → A.Ok P H T.names → (f A).Ok P H T.names) : (T.change i f).Ok P H := by
  refine ⟨fun j A g => ?_, k.2⟩
  rw [change_names T i f n]
  simp only [change_get, Option.map_eq_some_iff] at g
  obtain ⟨A₀, g, rfl⟩ := g
  split
  · rename_i e; cases e; exact h _ g (k.1 _ _ g)
  · exact k.1 _ _ g

theorem Team.Ok.grow {T : Team} (k : T.Ok P H) (h : ∀ x ∈ H, x ∈ H') : T.Ok P H' :=
  ⟨fun i A g => (k.1 i A g).grow h (fun _ _ n => n), k.2⟩

-- A new message keeps an agent safe, if it fits.
theorem Running.Ok.message {A : Running} (k : A.Ok P H N)
    (h : ∀ B d, P.agents.find? (·.name = B.name) = some B → A.agent = (B.start d .clean 0).agent → m.Ok P (Good P H N) B) :
    Running.Ok P H N { A with queue := A.queue ++ [m] } := by
  obtain ⟨B, d, f, g, l, a, e, q, o⟩ := k
  refine ⟨B, d, f, g, l, a, e, fun m' i => ?_, o⟩
  simp at i
  rcases i with i | rfl
  · exact q m' i
  · exact h B d f a

-- `stop` changes nothing but `stopping`.
theorem stop_get (T : Team) (j i : Nat) :
    ∃ s, (T.stop j).agents[i]? = (T.agents[i]?).map fun A => { A with stopping := s } := by
  have h (l before : List Running) (i : Nat) : ∃ s, (l.foldl (init := before) fun before B =>
      let told := before.length = j || B.parent.any fun p => before[p]?.any (·.stopping)
      before ++ [{ B with stopping := B.stopping || told }])[i]? =
        if i < before.length then before[i]? else (l[i - before.length]?).map fun A => { A with stopping := s } := by
    induction l generalizing before with
    | nil => exact ⟨false, by simp⟩
    | cons B l ih =>
      simp only [List.foldl_cons]
      obtain ⟨s, h⟩ := ih (before ++ [{ B with stopping := B.stopping ||
        (before.length = j || B.parent.any fun p => before[p]?.any (·.stopping)) }])
      by_cases e : i = before.length
      · exact ⟨_, by rw [h]; subst e; simp; rfl⟩
      · refine ⟨s, ?_⟩
        rw [h]
        simp only [List.length_append, List.length_singleton]
        by_cases lt : i < before.length
        · rw [ite_eq_left (by omega), ite_eq_left lt, List.getElem?_append_left lt]
        · rw [ite_eq_right (by omega), ite_eq_right lt]
          have : i - before.length = (i - (before.length + 1)) + 1 := by omega
          rw [this]; simp
  obtain ⟨s, h⟩ := h T.agents [] i
  exact ⟨s, by simpa [Team.stop] using h⟩

theorem stop_names (T : Team) (j : Nat) : (T.stop j).names = T.names := by
  funext i; obtain ⟨s, h⟩ := stop_get T j i; simp [Team.names, h, Function.comp_def]

theorem Team.Ok.stop {T : Team} (k : T.Ok P H) (j : Nat) : (T.stop j).Ok P H := by
  refine ⟨fun i A g => ?_, k.2⟩
  obtain ⟨s, h⟩ := stop_get T j i
  rw [stop_names]
  rw [h, Option.map_eq_some_iff] at g
  obtain ⟨A₀, g, rfl⟩ := g
  exact k.1 i A₀ g

/-! ## Asking and answering -/

-- While an agent waits for an answer, the others can't change what it was doing.
def Kept (A B : Running) : Prop :=
  B.agent = A.agent ∧ B.expr = A.expr ∧ B.reason = A.reason ∧ B.goal = A.goal ∧ A.budget ≤ B.budget

-- A safe agent asks for something that makes sense, and a good answer keeps it safe.
theorem Running.Ok.answer {A : Running} (k : A.Ok P H N) (m : A.expr.move = .ask q next) :
    ∃ B d, P.agents.find? (·.name = B.name) = some B ∧ A.agent = (B.start d .clean 0).agent ∧
      ∃ s l, q.expr.Ok P B (Good P H N) .empty A.reason s l A.reason ∧
        ∀ d', Good P H N d'.val s → d'.label ≤ l → ∀ n g st ex, (P.goals = [] → g = none) →
          Running.Ok P H N { A with expr := next d', budget := n, goal := g, steps := st, exceptions := ex } := by
  obtain ⟨B, d, f, g, l, a, ⟨t, l', κ, e⟩, q, o⟩ := k
  have := Expr.move_ok e
  rw [m] at this
  obtain ⟨s, l₂, k, ans⟩ := this
  exact ⟨B, d, f, a, s, l₂, k, fun d' v b _ _ _ _ o' =>
    ⟨B, d, f, g, l, a, ⟨t, l', κ, ans _ (fun _ _ g => g) d' v b⟩, q, o'⟩⟩

-- The answer `f` to the question `q` of agent `i` keeps the team safe, whatever the answer is, and however late.
def Later (P : Program) (i : Nat) (A : Running) (q : Ask) (f : Val → Team → Team) : Prop :=
  ∀ H T B v, T.Ok P H → (i, q) ∈ H → T.agents[i]? = some B → Kept A B → (f v T).Ok P H

theorem tool_answer {A : Running} {ans : Val → Val} (m : A.expr.move = .ask q next)
    (h : ∀ B N H s l, q.expr.Ok P B (Good P H N) .empty A.reason s l A.reason →
      ∀ v, Good P H N (ans v) s ∧ A.reason.join l₀ ≤ l) :
    Later P i A q fun v T => T.change i fun A' =>
      { A' with expr := next ⟨ans v, A.reason.join l₀⟩, budget := A'.budget - cost } := by
  intro H T B v k _ g ⟨_, e, r, _, _⟩
  refine k.change (fun _ => rfl) fun A' g' ok => ?_
  rw [g] at g'; cases g'
  rw [← e] at m
  obtain ⟨C, d, _, _, s, l, a, ans⟩ := ok.answer m
  rw [r] at a
  have := h _ _ _ _ _ a v
  exact ans _ this.1 this.2 _ _ _ _ (ok.choose_spec.choose_spec.2.2.2.2.2.2)

theorem Team.Ok.ask {T : Team} (S : P.Safe) (k : T.Ok P H) (g : T.agents[i]? = some A) (m : A.expr.move = .ask q next)
    (h : (i, q) ∈ H) (no : ∀ g s d, q ≠ .offPlan g s d) :
    match T.ask P i A q next with
    | .team T' => T'.Ok P H
    | .outside _ f => Later P i A q f
    | _ => False := by
  have ok := k.1 i A g
  have o := ok.choose_spec.choose_spec.2.2.2.2.2.2
  obtain ⟨B, d, f, a, s, l, e, ans⟩ := ok.answer m
  have r : A.reason ≤ A.reason := by grind
  -- Go on with a good answer.
  have go {v l' c} (x : Good P H T.names v s) (y : A.reason.join l' ≤ l) :
      (T.change i fun A' => { A' with expr := next ⟨v, A.reason.join l'⟩, budget := A'.budget - c }).Ok P H :=
    k.change (fun _ => rfl) fun A' g' _ => by rw [g] at g'; cases g'; exact ans _ x y _ _ _ _ o
  cases q with
  | offPlan => exact absurd rfl (no _ _ _)
  | self =>
    obtain ⟨rfl, x, _⟩ := e
    exact go (.address (by simp [Team.names, g, a, Agent.start])) (by grind)
  | commit c =>
    obtain ⟨⟨G, c⟩, rfl, x, _⟩ := e
    simp only [Team.ask, c]
    refine k.change (fun _ => rfl) fun A' g' _ => ?_
    rw [g] at g'; cases g'
    exact ans ⟨.unit, _⟩ .unit (by grind) _ _ _ _ (fun n => by simp [n] at c)
  | reflect c =>
    obtain ⟨⟨G, c'⟩, rfl, x, _⟩ := e
    simp only [Team.ask]
    refine go ?_ (by grind)
    split
    · refine .some (.checked (fun r f => ?_) (.inr h))
      have n₁ := List.find?_some c'
      have n₂ := List.find?_some f
      simp at n₁ n₂
      exact absurd (n₂.trans n₁.symm) (S.goal _ (List.mem_of_find?_eq_some c') _ (List.mem_of_find?_eq_some f))
    · exact .none
  | test p d =>
    obtain ⟨r, m, c, x, rfl, y, _⟩ := e
    have n := List.find?_some c
    simp at n
    simp only [Team.ask, c]
    refine go ?_ (by have := x.2; grind)
    split
    · rename_i pass
      rw [n]
      refine .some (.checked (fun r' f => ?_) (.inl ⟨_, h⟩))
      rw [c] at f; cases f; exact pass
    · exact .none
  | verify q d =>
    obtain ⟨r, m, c, x, rfl, y, _⟩ := e
    obtain ⟨params, c'⟩ := S.inputs r (List.mem_of_find?_eq_some c)
    have n := List.find?_some c
    simp at n
    obtain ⟨v, l''⟩ := d
    obtain ⟨x, z⟩ := x
    -- `w` is the evidence, and `v` was checked by `who`.
    have yes {who v w v₀} (x : Good P H T.names (.checked r.rule who v) (.checked r.rule))
        (e : v₀ = .checked r.rule who v ∨ v₀ = .pair (.checked r.rule who v) w) 
        (h : (i, .verify q ⟨v₀, l''⟩) ∈ H) :
        Good P H T.names (if who ≠ i && r.passes params v w then .some (.verified r.name v) else .none) (.option (.verified q)) := by
      split
      · rename_i pass
        simp at pass
        rw [n]
        exact .some (.verified c c' pass.2 x pass.1 h e)
      · exact .none
    split at x
    · cases x with
      | checked p₁ p₂ =>
        simp only [Team.ask, c, c']
        exact go (yes (.checked p₁ p₂) (.inl rfl) h) (by simp only at z ⊢; grind)
    · cases x with
      | pair x₁ x₂ => cases x₁ with
        | checked p₁ p₂ =>
          simp only [Team.ask, c, c']
          exact go (yes (.checked p₁ p₂) (.inr rfl) h) (by simp only at z ⊢; grind)
  | think t d n =>
    obtain ⟨_, _, x, _, rfl, y, _⟩ := e
    simp only [Team.ask]
    by_cases enough : n ≤ A.budget
    · simp only [enough, ite_true]
      intro H T B v k h g kept
      exact tool_answer (ans := fun v => if v.hasTy (.option t) then v else .none) (cost := n) (l₀ := d.label) m
        (fun B N H s l e v => by
          obtain ⟨_, _, x, _, rfl, y, _⟩ := e
          refine ⟨?_, by have := x.2; grind⟩
          split
          · exact hasTy_good _ _ ‹_›
          · exact .none) H T B v k h g kept
    · simp only [enough, ite_false]
      exact go .none (by have := x.2; grind)
  | use u d | approve u d =>
    have c : ∃ u', P.tools.find? (·.name = u) = some u' := by
      simp only [Ask.expr, Expr.Ok, Expr.Ok.tool] at e; grind
    obtain ⟨u', c⟩ := c
    simp only [Team.ask, c]
    exact tool_answer (ans := fun v => if v.hasTy (.option u'.output) then v else .none) (cost := 0)
      (l₀ := u'.returns.join d.label) m
      (fun B N H s l e v => by
        simp only [Ask.expr, Expr.Ok, Expr.Ok.tool, c, Atom.Ok] at e
        obtain ⟨_, _, ⟨e', _, x⟩, e⟩ := e
        cases e'
        refine ⟨?_, by grind⟩
        have : s = .option u'.output := by grind
        subst this
        split
        · exact hasTy_good _ _ ‹_›
        · exact .none)
  | giveUp =>
    obtain ⟨tells, rfl, y, _⟩ := e
    cases up : A.parent <;> simp only [Team.ask, up]
    · exact tool_answer (P := P) (ans := fun _ => .unit) (cost := 0) (l₀ := .clean) m
        (fun B N H s l e v => by obtain ⟨_, rfl, y, _⟩ := e; exact ⟨.unit, by grind⟩)
    · refine (go (v := .unit) (l' := .clean) (c := 0) .unit (by grind)).change (fun _ => rfl) fun A' _ ok' => ?_
      refine ok'.message fun B' d' f' a' h' e' => ?_
      have n := List.find?_some e'
      simp [a, Agent.start] at n
      have mem := List.mem_of_find?_eq_some e'
      have := tells B' (List.mem_of_find?_eq_some f') h' mem n
      have why : h'.why P B' = h'.inputLabel := by
        simp only [Handler.why]
        rw [ite_eq_left]
        simp
        exact ⟨B, List.mem_of_find?_eq_some f, n⟩
      refine ⟨?_, this.1, why ▸ this.1⟩
      rw [this.2, change_names T i _ (by intro; rfl)]
      exact .address (by simp [Team.names, g, a, Agent.start])
  | stop d => 
    obtain ⟨A', _, x, no', rfl, y, _⟩ := e
    obtain ⟨v, l''⟩ := d
    obtain ⟨x, z⟩ := x
    have next := go (v := .unit) (l' := .clean) (c := 0) .unit (by grind)
    cases x with
    | sender => exact absurd rfl no'
    | address =>
      simp only [Team.ask]
      split
      · exact next.stop _
      · exact next
  | send h' d a' =>
    obtain ⟨A', B', h₀, _, _, x, fB, fh, x', y₁, y₂, no', rfl, y, _⟩ := e
    obtain ⟨v, l''⟩ := a'
    obtain ⟨x, z⟩ := x
    have next := go (v := .unit) (l' := .clean) (c := 0) .unit (by grind)
    cases x with
    | sender => exact absurd rfl no'
    | @address j _ to =>
      refine next.change (fun _ => rfl) fun C g' ok' => ?_
      refine ok'.message fun C' d' f' a' h'' e' => ?_
      -- The agent at this address is the one that the checker looked at.
      have : C' = B' := by
        have n := List.find?_some fB
        simp at n
        have : (T.change i _).names j = some C.agent.name := congrArg (·.map (·.agent.name)) g'
        rw [change_names T i _ (by intro; rfl), to] at this
        have := (Option.some.inj this).symm
        rw [a'] at this
        simp only [Agent.start] at this
        rw [this, fB] at f'
        exact (Option.some.inj f').symm
      subst this
      rw [fh] at e'; cases e'
      rw [change_names T i _ (by intro; rfl)]
      have := x'.2
      simp only at z
      refine ⟨x'.1, by simp only; grind, ?_⟩
      simp only [Handler.why]
      split <;> grind
  | spawn A' d₀ n =>
    obtain ⟨B', _, fB, x, y₁, y₂, rfl, y, _⟩ := e
    have nB := List.find?_some fB
    simp at nB
    simp only [Team.ask, fB]
    by_cases enough : n ≤ A.budget
    · simp only [enough, ite_true]
      have len : i < T.agents.length := by
        have := List.getElem?_eq_some_iff.mp g; exact this.1
      -- The names before, and the new one.
      generalize new : ({ B'.start { d₀ with label := A.reason.join d₀.label } A.reason n with
        parent := some i, stopping := A.stopping } : Running) = C
      generalize tn : ({ T.change i _ with agents := (T.change i _).agents ++ [C] } : Team) = T'
      have get (j : Nat) (D : Running) (g' : T'.agents[j]? = some D) :
          (∃ D₀, T.agents[j]? = some D₀ ∧ D = if i = j then { D₀ with
            expr := next ⟨.some (.address T.agents.length), A.reason.join .clean⟩, budget := D₀.budget - n } else D₀) ∨
          (j = T.agents.length ∧ D = C) := by
        subst tn
        simp only [List.getElem?_append] at g'
        split at g'
        · left
          simp only [change_get, Option.map_eq_some_iff] at g'
          obtain ⟨D₀, g', e⟩ := g'
          exact ⟨D₀, g', by rw [← e]⟩
        · right
          rename_i big
          simp [Team.change] at g' big
          have : j - T.agents.length = 0 := by
            cases h : j - T.agents.length with | zero => rfl | succ => simp [h] at g'
          rw [this] at g'
          exact ⟨by omega, by simpa using g'.symm⟩
      have old : ∀ j N, T.names j = some N → T'.names j = some N := by
        intro j N h'
        simp only [Team.names, Option.map_eq_some_iff] at h'
        obtain ⟨D, g', rfl⟩ := h'
        have lt := (List.getElem?_eq_some_iff.mp g').1
        subst tn
        simp only [Team.names, List.getElem?_append]
        rw [ite_eq_left (by simpa [Team.change] using lt), change_get, g']
        simp; split <;> rfl
      have added : T'.names T.agents.length = some A' := by
        subst tn; subst new
        simp [Team.names, Team.change, Agent.start, nB]
      refine ⟨fun j D g' => ?_, by subst tn; exact k.2⟩
      rcases get j D g' with ⟨D₀, g₀, rfl⟩ | ⟨_, rfl⟩
      · have ok₀ := (k.1 j D₀ g₀).grow (fun _ h => h) old
        split
        · rename_i e; subst e
          rw [g] at g₀; cases g₀
          obtain ⟨_, _, _, _, s, l₂, e, ans⟩ := ok₀.answer m
          obtain ⟨_, _, _, _, _, _, rfl, y, _⟩ := e
          exact ans _ (.some (.address added)) (by grind) _ _ _ _ o
        · exact ok₀
      · subst new
        have fB' : P.agents.find? (·.name = B'.name) = some B' := by rw [nB]; exact fB
        have v : Good P H T'.names d₀.val B'.input := x.1.grow (fun _ h => h) old
        have b : A.reason.join d₀.label ≤ B'.inputLabel := by have := x.2; grind
        obtain ⟨t, l, κ, e⟩ := S.body B' (List.mem_of_find?_eq_some fB) H T'.names
        exact ⟨B', { d₀ with label := A.reason.join d₀.label }, fB', v, b, rfl,
          ⟨t, l, κ, (Expr.fill_ok (d := { d₀ with label := A.reason.join d₀.label }) v b e).grow (fun _ _ g => g) y₂⟩,
          by simp [Agent.start], fun _ => rfl⟩
    · simp only [enough, ite_false]
      exact go .none (by grind)

-- An agent never makes up the question of a plan by itself.
theorem Running.Ok.no_offPlan {A : Running} (k : A.Ok P H N) (m : A.expr.move = .ask q next) :
    ∀ g s d, q ≠ .offPlan g s d := by
  obtain ⟨_, _, _, _, _, _, e, _⟩ := k.answer m
  rintro g s d rfl
  simp [Ask.expr, Expr.Ok, Atom.Ok, Ctx.empty] at e

-- The result of a question is safe.
def Result.Ok (P : Program) (H : History) (i : Nat) (A : Running) (q : Ask) : Result → Prop
  | .team T' => T'.Ok P H
  | .outside _ f => Later P i A q f
  | _ => False

-- The same when the question is first compared with the plan.
theorem Team.Ok.askOnPlan {T : Team} (S : P.Safe) (k : T.Ok P H) (g : T.agents[i]? = some A)
    (m : A.expr.move = .ask q next) (h : (i, q) ∈ H) :
    (T.askOnPlan P i A q next).Ok P H i A q := by
  have ok := k.1 i A g
  have o := ok.choose_spec.choose_spec.2.2.2.2.2.2
  have asked : (T.ask P i A q next).Ok P H i A q := by
    have := k.ask S g m h (ok.no_offPlan m)
    revert this; cases T.ask P i A q next <;> exact id
  -- Changing what is left of the plan is safe.
  have cross {H} {T : Team} (k : T.Ok P H) (n : P.goals ≠ []) (G : Running → Option Goal) (st : Running → List Action) (ex : Running → Nat) :
      (T.change i fun A => { A with goal := G A, steps := st A, exceptions := ex A }).Ok P H :=
    k.change (fun _ => rfl) fun A' _ ok => by
      obtain ⟨B, d, a, b, c, e, x, y, _⟩ := ok
      exact ⟨B, d, a, b, c, e, x, y, fun n' => absurd n' n⟩
  simp only [Team.askOnPlan]
  split
  · exact asked
  · rename_i s d _ act
    split
    · rename_i g' plan
      have n : P.goals ≠ [] := by
        intro n; simp [o n] at plan
      have either {H} {T : Team} (k : T.Ok P H) (b : Bool)
          (G : Running → Option Goal) (st : Running → List Action) (ex : Running → Nat) : Team.Ok P H (if (!b) = true then T else
          T.change i fun A => { A with goal := G A, steps := st A, exceptions := ex A }) := by
        cases b
        · exact k
        · exact cross k n G st ex
      cases r : T.ask P i A q next with
      | team => rw [r] at asked; exact either asked _ _ _ _
      | outside =>
        rw [r] at asked
        intro H T B v k h g kept
        exact either (asked H T B v k h g kept) _ _ _ _
      | _ => rw [r] at asked; exact asked
    · split
      · rename_i refused
        have n : P.goals ≠ [] := by
          intro n; simp [k.2 n] at refused
        refine k.change (fun _ => rfl) fun A' g' _ => ?_
        rw [g] at g'; cases g'
        obtain ⟨B, d', f, a, _, _, e, _⟩ := ok.answer m
        have tells : Tells P B A.reason := by
          cases q <;> simp only [Ask.action] at act <;> first | contradiction | skip
          all_goals (simp only [Ask.expr, Expr.Ok, Expr.Ok.step] at e; grind)
        obtain ⟨B', d, f', v, b, a', _, y, z⟩ := ok
        have : B' = B := by
          have : B'.name = B.name := by have := a.symm.trans a'; simpa [Agent.start] using (congrArg (·.name) this).symm
          rw [this, f] at f'; exact (Option.some.inj f').symm
        subst this
        exact ⟨B', d, f', v, b, a', ⟨.unit, A.reason, A.reason, tells, rfl, by grind, by grind⟩, y, z⟩
      · split
        · exact asked
        · exact asked
        · rename_i goal _
          have n : P.goals ≠ [] := by
            intro n; have := o n; grind
          intro H T B v k h g kept
          simp only
          split
          · exact cross k n _ _ _
          · exact ⟨k.1, fun n' => absurd n' n⟩

/-! ## Moves -/

-- What agent `i` asks for, if its next move is a question.
def Team.asked (T : Team) (i : Nat) : History :=
  match T.agents[i]?.map fun A : Running => A.expr.move with
  | some (.ask q _) => [(i, q)]
  | _ => []

-- Taking the next message is safe.
theorem Running.Ok.takeMessage {A A' : Running} (S : P.Safe) (k : A.Ok P H N) (t : A.takeMessage = some A') :
    A'.Ok P H N ∧ A'.agent = A.agent ∧ A'.budget = A.budget := by
  obtain ⟨B, d, f, g, l, a, e, q, o⟩ := k
  simp only [Running.takeMessage] at t
  split at t <;> try contradiction
  split at t <;> try contradiction
  rename_i m rest queue
  rw [Option.map_eq_some_iff] at t
  obtain ⟨h, t, rfl⟩ := t
  refine ⟨⟨B, d, f, g, l, a, ?_, fun m' i => q m' (by rw [queue]; exact .tail _ i), fun _ => rfl⟩, rfl, rfl⟩
  have mem := List.mem_of_find?_eq_some f
  simp only [a, Agent.start, List.find?_map, Option.map_eq_some_iff] at t
  obtain ⟨h₀, t, rfl⟩ := t
  have same : (fun h : Handler => decide (h.name = m.handler)) ∘ (fun h : Handler =>
      if h.param = B.param then h else { h with body := h.body.fill B.param d }) = fun h : Handler => decide (h.name = m.handler) := by
    funext h; simp only [Function.comp]; split <;> rfl
  rw [same] at t
  obtain ⟨x, y, z⟩ := q m (by rw [queue]; exact .head _) h₀ t
  obtain ⟨t', l', κ, e⟩ := S.handler B mem h₀ (List.mem_of_find?_eq_some t) H N
  have param := S.param B mem
  refine ⟨t', l', κ, Expr.Ok.grow (fun _ _ g => g) z ?_⟩
  refine Expr.fill_ok (s := .agent "sender") (m := h₀.why P B) .sender z ?_
  split
  · rename_i eq
    refine Expr.fill_ok x y ?_
    rw [eq] at e ⊢
    rwa [Ctx.add_swap _ param, Ctx.add_same] at e
  · rename_i ne
    refine Expr.fill_ok x y ?_
    refine Expr.fill_ok g l ?_
    rwa [Ctx.add_swap _ param, Ctx.add_swap _ (Ne.symm ne)] at e

-- Every move of a safe team is safe, and no agent is ever stuck.
theorem Team.Ok.move {T : Team} (S : P.Safe) (k : T.Ok P H) (g : T.agents[i]? = some A) :
    match T.move P i with
    | .team T' => T'.Ok P (T.asked i ++ H)
    | .outside _ f => ∃ q next, A.expr.move = .ask q next ∧ Later P i A q f
    | .waiting => True
    | .stuck => False := by
  have k' : T.Ok P (T.asked i ++ H) := k.grow (fun _ h => List.mem_append_right _ h)
  have ok := k'.1 i A g
  obtain ⟨B, d, f, v, l, a, ⟨t, l', κ, e⟩, q, o⟩ := id ok
  have mv := Expr.move_ok e
  simp only [Team.move, g]
  cases m : A.expr.move with
  | stuck => rw [m] at mv; exact mv
  | step why e' =>
    rw [m] at mv
    exact k'.change (fun _ => rfl) fun A' g' _ => by
      rw [g] at g'; cases g'
      exact ⟨B, d, f, v, l, a, ⟨t, l', κ, mv⟩, q, o⟩
  | ask q next =>
    have h : (i, q) ∈ T.asked i ++ H := by simp [Team.asked, g, m]
    have := k'.askOnPlan S g m h
    simp only
    cases r : T.askOnPlan P i A q next <;> rw [r] at this
    · exact this
    · exact ⟨q, next, rfl, this⟩
    · exact this.elim
    · exact this.elim
  | done =>
    simp only
    cases t : A.takeMessage with
    | some A' =>
      have := ok.takeMessage S t
      refine ⟨fun j C g' => ?_, k'.2⟩
      have names : (T.change i fun _ => A').names = T.names := by
        funext j
        simp only [Team.names, change_get, Option.map_map]
        by_cases e : i = j
        · subst e; simp [g, this.2.1]
        · simp [e, Function.comp_def]
      rw [names]
      simp only [change_get, Option.map_eq_some_iff] at g'
      obtain ⟨C₀, g', rfl⟩ := g'
      split
      · exact this.1
      · exact k'.1 _ _ g'
    | none =>
      simp only
      split
      · rename_i e
        split at e <;> cases e
        refine Team.Ok.change ?_ (fun _ => rfl) (fun _ _ h => h)
        exact k'.change (fun _ => rfl) (fun _ _ h => h)
      · rename_i e; split at e <;> cases e
      · trivial
      · rename_i e; split at e <;> cases e

/-! ## Budgets, and what the others can change -/

-- What was spent, and what is left.
def Team.total (T : Team) : Nat := T.spent + (T.agents.map (·.budget)).sum

theorem total_change {T : Team} (g : T.agents[i]? = some A) (f : Running → Running) :
    (T.change i f).total + A.budget = T.total + (f A).budget := by
  have h (l : List Running) (i : Nat) (g : l[i]? = some A) :
      ((l.modify i f).map (·.budget)).sum + A.budget = (l.map (·.budget)).sum + (f A).budget := by
    induction l generalizing i with
    | nil => simp at g
    | cons B l ih => cases i with
      | zero => simp at g; subst g; simp; omega
      | succ i => simp at g; have := ih i g; simp; omega
  have := h T.agents i g
  simp only [Team.total, Team.change]; omega

theorem change_none {T : Team} (g : T.agents[i]? = none) (f : Running → Running) : T.change i f = T := by
  have : T.agents.modify i f = T.agents := List.modify_eq_self (by simpa using g)
  simp [Team.change, this]

theorem change_spent (T : Team) (i : Nat) (f : Running → Running) : (T.change i f).spent = T.spent := rfl

theorem total_change_le (T : Team) (i : Nat) (f : Running → Running) (h : ∀ A, (f A).budget ≤ A.budget) :
    (T.change i f).total ≤ T.total := by
  cases g : T.agents[i]? with
  | none => rw [change_none g]; omega
  | some A => have := total_change g f; have := h A; omega

theorem total_stop (T : Team) (j : Nat) : (T.stop j).total = T.total := by
  have : (T.stop j).agents.map (·.budget) = T.agents.map (·.budget) := by
    apply List.ext_getElem?
    intro i; obtain ⟨s, h⟩ := stop_get T j i; simp [h, Function.comp_def]
  simp [Team.total, this]; rfl

-- Every agent but `i` keeps what it was doing.
def Moved (i : Nat) (T T' : Team) : Prop :=
  ∀ k A, k ≠ i → T.agents[k]? = some A → ∃ B, T'.agents[k]? = some B ∧ Kept A B

theorem Kept.refl (A : Running) : Kept A A := ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem Kept.trans (h : Kept A B) (k : Kept B C) : Kept A C :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.1.trans h.2.2.1, k.2.2.2.1.trans h.2.2.2.1, Nat.le_trans h.2.2.2.2 k.2.2.2.2⟩

theorem Moved.trans (h : Moved i T T') (k : Moved i T' T'') : Moved i T T'' := fun j A n g => by
  obtain ⟨B, g, x⟩ := h j A n g
  obtain ⟨C, g, y⟩ := k j B n g
  exact ⟨C, g, x.trans y⟩

theorem moved_self (T : Team) (f) : Moved i T (T.change i f) := fun j A n g =>
  ⟨A, by simp [g, Ne.symm n], .refl A⟩

theorem moved_other (T : Team) (j) (f) (h : ∀ A, Kept A (f A)) : Moved i T (T.change j f) := fun k A _ g => by
  by_cases e : j = k
  · exact ⟨f A, by simp [g, e], h A⟩
  · exact ⟨A, by simp [g, e], .refl A⟩

theorem moved_stop (T : Team) (j) : Moved i T (T.stop j) := fun k A _ g => by
  obtain ⟨s, h⟩ := stop_get T j k
  exact ⟨{ A with stopping := s }, by simp [h, g], .refl A⟩

-- A move of agent `i` changes only `i`, and the team never has more to spend than before.
def Result.Fair (i : Nat) (A : Running) (T : Team) : Result → Prop
  | .team T' => Moved i T T' ∧ T'.total ≤ T.total
  | .outside _ f => ∀ T v, Moved i T (f v T) ∧
      ∀ B, T.agents[i]? = some B → A.budget ≤ B.budget → (f v T).total ≤ T.total
  | _ => True

theorem ask_fair {T : Team} (g : T.agents[i]? = some A) : (T.ask P i A q next).Fair i A T := by
  have go (T : Team) (v l c) : Moved i T (T.change i fun A' => { A' with expr := next ⟨v, l⟩, budget := A'.budget - c }) ∧
      (T.change i fun A' => { A' with expr := next ⟨v, l⟩, budget := A'.budget - c }).total ≤ T.total :=
    ⟨moved_self T _, total_change_le T i _ fun A => Nat.sub_le _ _⟩
  have out {q : Ask} (v : Val → Val) (l c) : (Result.outside q fun x T =>
      T.change i fun A' => { A' with expr := next ⟨v x, l⟩, budget := A'.budget - c }).Fair i A T :=
    fun T x => ⟨(go T _ _ _).1, fun _ _ _ => (go T _ _ _).2⟩
  have tell (T T' : Team) (j m) (h : Moved i T T' ∧ T'.total ≤ T.total) :
      Moved i T (T'.change j fun B => { B with queue := B.queue ++ [m] }) ∧
        (T'.change j fun B => { B with queue := B.queue ++ [m] }).total ≤ T.total :=
    ⟨h.1.trans (moved_other _ _ _ fun A => .refl A), Nat.le_trans (total_change_le _ _ _ fun _ => Nat.le_refl _) h.2⟩
  cases q with
  | self => exact go _ _ _ 0
  | commit => simp only [Team.ask]; split; trivial; exact ⟨moved_self T _, total_change_le T i _ fun A => Nat.sub_le _ _⟩
  | reflect => exact go _ _ _ 0
  | test => simp only [Team.ask]; split; trivial; exact go _ _ _ 0
  | verify =>
    simp only [Team.ask]
    split
    · split
      · trivial
      · exact go _ _ _ 0
    · trivial
  | giveUp =>
    simp only [Team.ask]
    split
    · exact out (fun _ => .unit) _ 0
    · exact tell _ _ _ _ (go _ _ _ 0)
  | stop a =>
    simp only [Team.ask]
    split <;> try trivial
    rename_i e; cases e
    have := go T .unit (A.reason.join .clean) 0
    simp only [Result.Fair]
    split
    · exact ⟨this.1.trans (moved_stop _ _), by rw [total_stop]; exact this.2⟩
    · exact this
  | send h m a =>
    simp only [Team.ask]
    split <;> try trivial
    rename_i e; cases e
    exact tell _ _ _ _ (go _ _ _ 0)
  | use | approve => simp only [Team.ask]; split; trivial; exact out (fun v => if v.hasTy _ then v else .none) _ 0
  | offPlan => trivial
  | think t d n =>
    simp only [Team.ask]
    split
    · rename_i enough
      refine fun T v => ⟨(go T _ _ _).1, fun B g b => ?_⟩
      have := total_change g fun A' => { A' with
        expr := next ⟨if v.hasTy (.option t) then v else .none, A.reason.join d.label⟩, budget := A'.budget - n }
      simp only [Team.total, change_spent] at this ⊢
      omega
    · exact go _ _ _ 0
  | spawn A' d n =>
    simp only [Team.ask]
    split
    · trivial
    · split
      · rename_i enough
        constructor
        · intro j C ne g'
          obtain ⟨D, g₁, k⟩ := moved_self (i := i) T (fun A' => { A' with
            expr := next ⟨.some (.address T.agents.length), A.reason.join .clean⟩, budget := A'.budget - n }) j C ne g'
          exact ⟨D, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp g₁).1]; exact g₁, k⟩
        · have := total_change g fun A' => { A' with
            expr := next ⟨.some (.address T.agents.length), A.reason.join .clean⟩, budget := A'.budget - n }
          simp only [Team.total, List.map_append, List.sum_append, List.map_cons, List.map_nil, Agent.start] at this ⊢
          simp; omega
      · exact go _ _ _ 0

theorem move_fair {T : Team} (g : T.agents[i]? = some A) : (T.move P i).Fair i A T := by
  have cross {T T' : Team} (h : Moved i T T' ∧ T'.total ≤ T.total) (G : Running → Running) (k : ∀ A, (G A).budget = A.budget) :
      Moved i T (T'.change i G) ∧ (T'.change i G).total ≤ T.total :=
    ⟨h.1.trans (moved_self _ _), Nat.le_trans (total_change_le _ _ _ fun A => by rw [k]; exact Nat.le_refl _) h.2⟩
  have one (G : Running → Running) (k : ∀ A, (G A).budget = A.budget) (T : Team) :
      Moved i T (T.change i G) ∧ (T.change i G).total ≤ T.total :=
    cross ⟨fun _ A _ g => ⟨A, g, .refl A⟩, Nat.le_refl _⟩ G k
  simp only [Team.move, g]
  split
  · split
    · rename_i A' t
      have : A'.budget = A.budget := by
        simp only [Running.takeMessage] at t
        split at t <;> try contradiction
        split at t <;> try contradiction
        rw [Option.map_eq_some_iff] at t; obtain ⟨_, _, rfl⟩ := t; rfl
      have h := total_change g fun _ => A'
      exact ⟨moved_self _ _, by omega⟩
    · split
      · rename_i p n _ _ b
        refine ⟨(moved_self _ _).trans (moved_other _ _ _ fun A => ⟨rfl, rfl, rfl, rfl, by simp only; omega⟩), ?_⟩
        have h₁ := total_change g ({ · with budget := 0 })
        cases g₂ : (T.change i ({ · with budget := 0 })).agents[p]? with
        | none => rw [change_none g₂]; simp only at h₁; omega
        | some S =>
          have h₂ := total_change g₂ fun S => { S with budget := S.budget + n + 1 }
          simp only at h₁ h₂ ⊢; omega
      · trivial
  · rename_i why e _
    exact one (fun A => { A with expr := e, reason := A.reason.join why }) (fun _ => rfl) T
  · rename_i q next _
    have asked := ask_fair (P := P) (q := q) (next := next) g
    have either {T T' : Team} (h : Moved i T T' ∧ T'.total ≤ T.total) (b : Bool) (G : Running → Running)
        (k : ∀ A, (G A).budget = A.budget) : Moved i T (if (!b) = true then T' else T'.change i G) ∧
          (if (!b) = true then T' else T'.change i G).total ≤ T.total := by
      cases b
      · exact h
      · exact cross h G k
    simp only [Team.askOnPlan]
    split
    · exact asked
    · split
      · cases r : T.ask P i A q next <;> rw [r] at asked
        · refine either asked _ _ ?_; intro; rfl
        · rename_i next'
          intro T v
          have := asked T v
          have self (b : Bool) := either (T := next' v T) ⟨fun _ A _ g => ⟨A, g, .refl A⟩, Nat.le_refl _⟩ b
          constructor
          · refine this.1.trans (self _ _ ?_).1; intro; rfl
          · intro B g b
            refine Nat.le_trans (self _ _ ?_).2 (this.2 B g b); intro; rfl
        · trivial
        · trivial
      · split
        · exact one (fun A => { A with expr := .giveUp }) (fun _ => rfl) T
        · split
          · exact asked
          · exact asked
          · intro T v
            simp only
            split
            · have := fun (G : Running → Running) k => one G k T
              refine ⟨(this _ ?_).1, fun _ _ _ => (this _ ?_).2⟩ <;> intro <;> rfl
            · exact ⟨fun _ A _ g => ⟨A, g, .refl A⟩, fun _ _ _ => Nat.le_refl _⟩
  · trivial

/-! ## Runs -/

-- Everything that can happen: the history, the team, and the answers that are still to come.
-- The agents move in any order, and an answer can be anything and come at any time.
inductive Run (P : Program) (budget : Nat) : History → Team → (Nat → Option (Val → Team → Team)) → Prop where
  | start : P.agents.find? (·.name = "main") = some main →
      Run P budget [] { agents := [main.start ⟨.unit, .clean⟩ .clean budget] } fun _ => none
  | move : Run P budget H T w → w i = none → T.move P i = .team T' → Run P budget (T.asked i ++ H) T' w
  | ask : Run P budget H T w → w i = none → T.move P i = .outside q f →
      Run P budget (T.asked i ++ H) T fun j => if j = i then some f else w j
  | answer : Run P budget H T w → w i = some f → ∀ v, Run P budget H (f v T) fun j => if j = i then none else w j

-- An answer that is still to come will keep the team safe.
def Waits (P : Program) (H : History) (T : Team) (i : Nat) (f : Val → Team → Team) : Prop :=
  ∃ A B q next, T.agents[i]? = some B ∧ Kept A B ∧ A.expr.move = .ask q next ∧ (i, q) ∈ H ∧ Later P i A q f ∧
    ∀ T v, Moved i T (f v T) ∧ ∀ B, T.agents[i]? = some B → A.budget ≤ B.budget → (f v T).total ≤ T.total

theorem move_none {T : Team} (g : T.agents[i]? = none) : T.move P i = .stuck := by simp [Team.move, g]

-- At every moment of every run of a program that the checker accepts, the team is safe.
theorem Run.safe (S : P.Safe) (r : Run P budget H T w) :
    T.Ok P H ∧ T.total ≤ budget ∧ ∀ i f, w i = some f → Waits P H T i f := by
  induction r with
  | @start main m =>
    obtain ⟨main', m', input⟩ := S.main
    rw [m] at m'; cases m'
    have n := List.find?_some m
    simp at n
    refine ⟨⟨fun i A g => ?_, fun _ => rfl⟩, by simp [Team.total, Agent.start], fun _ _ h => by simp at h⟩
    cases i with
    | succ => simp at g
    | zero =>
      simp at g; subst g
      have clean (l : Label) : Label.clean ≤ l := by grind
      have v : Good P [] (Team.names { agents := [main.start ⟨.unit, .clean⟩ .clean budget] }) .unit main.input := by
        rw [input]; exact .unit
      obtain ⟨t, l, κ, e⟩ := S.body main (List.mem_of_find?_eq_some m) [] _
      exact ⟨main, ⟨.unit, .clean⟩, by rw [n]; exact m, v, clean _, rfl,
        ⟨t, l, κ, (Expr.fill_ok (d := ⟨.unit, .clean⟩) v (clean _) e).grow (fun _ _ g => g) (clean _)⟩,
        by simp [Agent.start], fun _ => rfl⟩
  | @move H T w i T' _ free m ih =>
    obtain ⟨k, b, a⟩ := ih
    cases g : T.agents[i]? with
    | none => rw [move_none g] at m; cases m
    | some A =>
      have h := k.move S g
      have fair := move_fair (P := P) g
      rw [m] at h fair
      refine ⟨h, Nat.le_trans fair.2 b, fun j f e => ?_⟩
      have ne : j ≠ i := by rintro rfl; rw [free] at e; cases e
      obtain ⟨A, B, q, next, g, k, m, h, rest⟩ := a j f e
      obtain ⟨C, g, k'⟩ := fair.1 j B ne g
      exact ⟨A, C, q, next, g, k.trans k', m, List.mem_append_right _ h, rest⟩
  | @ask H T w i q f _ free m ih =>
    obtain ⟨k, b, a⟩ := ih
    cases g : T.agents[i]? with
    | none => rw [move_none g] at m; cases m
    | some A =>
      have h := k.move S g
      have fair := move_fair (P := P) g
      rw [m] at h fair
      refine ⟨k.grow fun _ h => List.mem_append_right _ h, b, fun j f' e => ?_⟩
      simp only at e
      split at e
      · rename_i eq; subst eq; cases e
        obtain ⟨q, next, m, later⟩ := h
        exact ⟨A, A, q, next, g, .refl A, m, by simp [Team.asked, g, m], later, fair⟩
      · obtain ⟨A, B, q, next, g, k, m, h, rest⟩ := a j f' e
        exact ⟨A, B, q, next, g, k, m, List.mem_append_right _ h, rest⟩
  | @answer H T w i f _ e v ih =>
    obtain ⟨k, b, a⟩ := ih
    obtain ⟨A, B, q, next, g, kept, m, h, later, fair⟩ := a i f e
    refine ⟨later H T B v k h g kept, Nat.le_trans ((fair T v).2 B g kept.2.2.2.2) b, fun j f' e => ?_⟩
    simp only at e
    split at e
    · cases e
    · rename_i ne
      obtain ⟨A, B, q, next, g, k, m, h, rest⟩ := a j f' e
      obtain ⟨C, g, k'⟩ := (fair T v).1 j B ne g
      exact ⟨A, C, q, next, g, k.trans k', m, h, rest⟩

-- At this moment, agent `i` wants to ask `q` outside: the AI, a tool or the owner.
def Team.wants (P : Program) (T : Team) (i : Nat) (q : Ask) : Prop := ∃ f, T.move P i = .outside q f

-- What the checker makes sure of, for every question to the AI or a tool.
def Ask.Fine (P : Program) (H : History) (N : Nat → Option String) (B : Agent) : Ask → Prop
  | .think _ d _ => d.label ≤ P.model
  | .use t d => ∃ u, P.tools.find? (·.name = t) = some u ∧ t ∈ B.uses ∧ Good P H N d.val u.input ∧ d.label ≤ u.accepts
  | .approve t d => ∃ u, P.tools.find? (·.name = t) = some u ∧ t ∈ B.uses ∧ Good P H N d.val u.input
  | _ => True

theorem wants_fine {T : Team} (k : T.Ok P H) (w : T.wants P i q) :
    ∃ A B, T.agents[i]? = some A ∧ B ∈ P.agents ∧ A.agent.name = B.name ∧ q.Fine P H T.names B := by
  obtain ⟨f, w⟩ := w
  cases g : T.agents[i]? with
  | none => rw [move_none g] at w; cases w
  | some A =>
    have ok := k.1 i A g
    simp only [Team.move, g] at w
    split at w
    · split at w
      · cases w
      · split at w <;> cases w
    · cases w
    · rename_i q₀ next m
      obtain ⟨B, d, fB, a, s, l, e, _⟩ := ok.answer m
      refine ⟨A, B, rfl, List.mem_of_find?_eq_some fB, by simp [a, Agent.start], ?_⟩
      -- The question comes from `ask`, or from the plan.
      have ask {f} (w : T.ask P i A q₀ next = .outside q f) : q.Fine P H T.names B := by
        cases q₀ <;> simp only [Team.ask] at w
        case use t d | approve t d =>
          simp only [Ask.expr, Expr.Ok, Expr.Ok.tool, Atom.Ok] at e
          obtain ⟨u, _, ⟨c, i, v, b⟩, e⟩ := e
          split at w <;> cases w
          first | exact ⟨u, c, i, v, by simp only; grind⟩ | exact ⟨u, c, i, v⟩
        case think t d n =>
          simp only [Ask.expr, Expr.Ok, Atom.Ok] at e
          split at w <;> cases w
          simp only [Ask.Fine]; grind
        all_goals (repeat' split at w) <;> cases w <;> trivial
      simp only [Team.askOnPlan] at w
      split at w
      · exact ask w
      · split at w
        · split at w
          · cases w
          · rename_i r; cases w; exact ask r
          · rename_i no; exact absurd w (no _ _)
        · split at w
          · cases w
          · split at w
            · exact ask w
            · exact ask w
            · cases w; trivial
    · cases w

end mitra
