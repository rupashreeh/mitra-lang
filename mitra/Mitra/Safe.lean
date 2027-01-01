/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- What it means for a running agent to be safe, and why the checker makes sure of it.
import Mitra.TeamMove
import Mitra.Check

namespace mitra

/-! ## Labels -/

-- `a ≤ b`: data labelled `a` may go where `b` is allowed.
instance : LE Label := ⟨fun a b => a.allowed b = true⟩

@[grind =] theorem le_iff (a b : Label) :
    a ≤ b ↔ (a.untrusted = true → b.untrusted = true) ∧ (a.secret = true → b.secret = true) := by
  show a.allowed b = true ↔ _
  rcases a with ⟨_ | _, _ | _⟩ <;> simp [Label.allowed]

@[simp, grind =] theorem join_untrusted (a b : Label) : (a.join b).untrusted = (a.untrusted || b.untrusted) := rfl
@[simp, grind =] theorem join_secret (a b : Label) : (a.join b).secret = (a.secret || b.secret) := rfl
@[simp, grind =] theorem clean_untrusted : Label.clean.untrusted = false := rfl
@[simp, grind =] theorem clean_secret : Label.clean.secret = false := rfl

/-! ## Values -/

-- What the agents have asked for so far, and who asked.
abbrev History := List (Nat × Ask)

-- Agent `who` really made the checked value `checked p who v`.
def Made (H : History) (who : Nat) (p : String) (v : Val) : Prop :=
  (∃ l, (who, .test p ⟨v, l⟩) ∈ H) ∨ (who, .reflect p) ∈ H

-- The value `v` really has the type `t`. `N` gives the name of the agent at each address.
inductive Good (P : Program) (H : History) (N : Nat → Option String) : Val → Ty → Prop where
  | unit : Good P H N .unit .unit
  | bool : Good P H N (.bool b) .bool
  | num : Good P H N (.num n) .num
  | text : Good P H N (.text s) .text
  | pair : Good P H N v a → Good P H N w b → Good P H N (.pair v w) (.pair a b)
  | none : Good P H N .none (.option a)
  | some : Good P H N v a → Good P H N (.some v) (.option a)
  | address : N n = .some A → Good P H N (.address n) (.agent A)
  | sender : Good P H N (.address n) (.agent "sender")
  | checked : (∀ r, P.rules.find? (·.name = p) = .some r → r.passes v) → Made H who p v →
      Good P H N (.checked p who v) (.checked p)
  | verified : P.reviews.find? (·.name = q) = .some r → P.inputs r.rule = .some params →
      r.passes params v w → Good P H N (.checked r.rule who v) (.checked r.rule) → who ≠ other →
      (other, .verify q ⟨e, l⟩) ∈ H → (e = .checked r.rule who v ∨ e = .pair (.checked r.rule who v) w) →
      Good P H N (.verified q v) (.verified q)

-- It stays true when the history grows and new agents join.
theorem Good.grow {P H N H' N'} (h : ∀ x ∈ H, x ∈ H') (n : ∀ i A, N i = .some A → N' i = .some A) :
    Good P H N v t → Good P H' N' v t := by
  intro g
  induction g with
  | unit => exact .unit
  | bool => exact .bool
  | num => exact .num
  | text => exact .text
  | pair _ _ a b => exact .pair a b
  | none => exact .none
  | some _ a => exact .some a
  | address e => exact .address (n _ _ e)
  | sender => exact .sender
  | checked a b => exact .checked a (b.imp (fun ⟨l, m⟩ => ⟨l, h _ m⟩) (h _))
  | verified a b c _ d e f ih => exact .verified a b c ih d (h _ e) f

-- An answer from outside that has the right type.
theorem hasTy_good (v : Val) (t : Ty) (h : v.hasTy t = true) : Good P H N v t := by
  induction v generalizing t with
  | pair v w hv hw =>
    cases t <;> simp [Val.hasTy] at h
    exact .pair (hv _ h.1) (hw _ h.2)
  | some v hv =>
    cases t <;> simp [Val.hasTy] at h
    exact .some (hv _ h)
  | address | checked | verified => simp [Val.hasTy] at h
  | unit => cases t <;> simp [Val.hasTy] at h; exact .unit
  | bool => cases t <;> simp [Val.hasTy] at h; exact .bool
  | num => cases t <;> simp [Val.hasTy] at h; exact .num
  | text => cases t <;> simp [Val.hasTy] at h; exact .text
  | none => cases t <;> simp [Val.hasTy] at h; exact .none

/-! ## Expressions -/

-- What the names mean.
abbrev Ctx := String → Option (Ty × Label)

def Ctx.add (Γ : Ctx) (x : String) (t : Ty) (l : Label) : Ctx := fun y => if y = x then some (t, l) else Γ y

def Atom.Ok (G : Val → Ty → Prop) (Γ : Ctx) (t : Ty) (l : Label) : Atom → Prop
  | .name x => ∃ l', Γ x = .some (t, l') ∧ l' ≤ l
  | .data d => G d.val t ∧ d.label ≤ l

-- If `me` gives up because of `κ`, its supervisor accepts that.
def Tells (P : Program) (me : Agent) (κ : Label) : Prop :=
  ∀ S ∈ P.agents, ∀ h ∈ S.handlers, h.name = failed me.name → κ ≤ h.inputLabel ∧ h.input = .agent me.name

-- The rules of TYPING.md. `e` gives a `t` with a label of at most `l`, and the reason is at most `κ'` after it.
def Expr.Ok (P : Program) (me : Agent) (G : Val → Ty → Prop) (Γ : Ctx) (κ : Label) (t : Ty) (l κ' : Label) : Expr → Prop
  | .atom a => a.Ok G Γ t l ∧ κ ≤ κ'
  | .assign x e₁ e₂ => ∃ t₁ l₁ κ₁, e₁.Ok P me G Γ κ t₁ l₁ κ₁ ∧ e₂.Ok P me G (Γ.add x t₁ l₁) κ₁ t l κ'
  | .ite a e₁ e₂ => ∃ m, a.Ok G Γ .bool m ∧ e₁.Ok P me G Γ (κ.join m) t l κ' ∧ e₂.Ok P me G Γ (κ.join m) t l κ'
  | .case a e₁ x e₂ => ∃ s m, a.Ok G Γ (.option s) m ∧ e₁.Ok P me G Γ (κ.join m) t l κ' ∧
      e₂.Ok P me G (Γ.add x s m) (κ.join m) t l κ'
  | .pair a b => ∃ s r m n, a.Ok G Γ s m ∧ b.Ok G Γ r n ∧ t = .pair s r ∧ m.join n ≤ l ∧ κ ≤ κ'
  | .first a => ∃ s, a.Ok G Γ (.pair t s) l ∧ κ ≤ κ'
  | .second a => ∃ s, a.Ok G Γ (.pair s t) l ∧ κ ≤ κ'
  | .some a => ∃ s, a.Ok G Γ s l ∧ t = .option s ∧ κ ≤ κ'
  | .self => t = .agent me.name ∧ κ ≤ l ∧ κ ≤ κ'
  | .giveUp => Tells P me κ ∧ t = .unit ∧ κ ≤ l ∧ κ ≤ κ'
  | .commit g => (∃ G, P.goals.find? (·.name = g) = .some G) ∧ t = .unit ∧ κ ≤ l ∧ κ ≤ κ'
  | .reflect g => (∃ G, P.goals.find? (·.name = g) = .some G) ∧ t = .option (.checked g) ∧ κ ≤ l ∧ κ ≤ κ'
  | .think s a _ => ∃ r m, a.Ok G Γ r m ∧ κ.join m ≤ P.model ∧ t = .option s ∧ κ.join m ≤ l ∧ κ ≤ κ' ∧ step κ
  | .use u a => ∃ u' m, tool u a u' m ∧ κ.join m ≤ u'.accepts ∧ t = .option u'.output ∧
      (κ.join m).join u'.returns ≤ l ∧ κ ≤ κ' ∧ step κ
  | .approve u a => ∃ u' m, tool u a u' m ∧ t = .option u'.output ∧
      (κ.join m).join u'.returns ≤ l ∧ κ ≤ κ' ∧ step κ
  | .test p a => ∃ r m, P.rules.find? (·.name = p) = .some r ∧ a.Ok G Γ (inputType r.params) m ∧
      t = .option (.checked p) ∧ κ.join m ≤ l ∧ κ ≤ κ'
  | .verify q a => ∃ r m, P.reviews.find? (·.name = q) = .some r ∧
      a.Ok G Γ (if r.params.isEmpty then .checked r.rule else .pair (.checked r.rule) (inputType r.params)) m ∧
      t = .option (.verified q) ∧ κ.join m ≤ l ∧ κ ≤ κ'
  | .stop a => ∃ A m, a.Ok G Γ (.agent A) m ∧ A ≠ "sender" ∧ t = .unit ∧ κ ≤ l ∧ κ ≤ κ'
  | .spawn A a _ => ∃ B m, P.agents.find? (·.name = A) = .some B ∧ a.Ok G Γ B.input m ∧ κ.join m ≤ B.inputLabel ∧
      κ ≤ B.reason ∧ t = .option (.agent A) ∧ κ ≤ l ∧ κ ≤ κ' ∧ step κ
  | .send h a b => ∃ A B h' m n, b.Ok G Γ (.agent A) n ∧ P.agents.find? (·.name = A) = .some B ∧
      B.handlers.find? (·.name = h) = .some h' ∧ a.Ok G Γ h'.input m ∧ (κ.join n).join m ≤ h'.inputLabel ∧
      κ.join n ≤ B.reason ∧ A ≠ "sender" ∧ t = .unit ∧ κ ≤ l ∧ κ ≤ κ' ∧ step κ
where
  tool (u : String) (a : Atom) (u' : Tool) (m : Label) : Prop :=
    P.tools.find? (·.name = u) = .some u' ∧ u ∈ me.uses ∧ a.Ok G Γ u'.input m
  -- With goals, the owner can say no to a step, and then the agent gives up.
  step (κ : Label) : Prop := P.goals ≠ [] → Tells P me κ

theorem Ctx.add_same (Γ : Ctx) : (Γ.add x t l).add x s m = Γ.add x s m := by
  funext y; simp only [Ctx.add]; split <;> rfl

theorem Ctx.add_swap (Γ : Ctx) (h : x ≠ y) : (Γ.add x t l).add y s m = (Γ.add y s m).add x t l := by
  funext z; simp only [Ctx.add]; grind

theorem Atom.Ok.grow {G G' : Val → Ty → Prop} (g : ∀ v t, G v t → G' v t) {a : Atom} (h : a.Ok G Γ t l) :
    a.Ok G' Γ t l := by
  cases a <;> simp_all [Atom.Ok]

theorem Tells.le (h : Tells P me κ) (k : κ₀ ≤ κ) : Tells P me κ₀ := by
  intro S s x y z
  have := h S s x y z
  grind

-- The same with a lower reason, and when more values are good.
theorem Expr.Ok.grow {G G' : Val → Ty → Prop} (g : ∀ v t, G v t → G' v t) {e : Expr} {κ κ₀ : Label} (k : κ₀ ≤ κ)
    (h : e.Ok P me G Γ κ t l κ') : e.Ok P me G' Γ κ₀ t l κ' := by
  have a {a : Atom} {Γ t l} (h : a.Ok G Γ t l) : a.Ok G' Γ t l := h.grow g
  have s (h : Expr.Ok.step P me κ) : Expr.Ok.step P me κ₀ := fun p => (h p).le k
  induction e generalizing Γ κ κ₀ t l κ' with
  | assign x e₁ e₂ h₁ h₂ =>
    obtain ⟨t₁, l₁, κ₁, a₁, a₂⟩ := h
    exact ⟨t₁, l₁, κ₁, h₁ k a₁ (fun h p => (h p).le k), h₂ (by grind) a₂ (fun h p => h p)⟩
  | ite b e₁ e₂ h₁ h₂ =>
    obtain ⟨m, b, a₁, a₂⟩ := h
    have k' : κ₀.join m ≤ κ.join m := by grind
    exact ⟨m, a b, h₁ k' a₁ (fun h p => (h p).le k'), h₂ k' a₂ (fun h p => (h p).le k')⟩
  | case b e₁ x e₂ h₁ h₂ =>
    obtain ⟨t', m, b, a₁, a₂⟩ := h
    have k' : κ₀.join m ≤ κ.join m := by grind
    exact ⟨t', m, a b, h₁ k' a₁ (fun h p => (h p).le k'), h₂ k' a₂ (fun h p => (h p).le k')⟩
  | giveUp => exact ⟨h.1.le k, h.2.1, by grind [Expr.Ok], by grind [Expr.Ok]⟩
  | _ => simp only [Expr.Ok, Expr.Ok.tool] at h ⊢; grind

-- The reason never goes down.
theorem Expr.Ok.le {e : Expr} (h : e.Ok P me G Γ κ t l κ') : κ ≤ κ' := by
  induction e generalizing Γ κ t l κ' with
  | assign x e₁ e₂ h₁ h₂ => obtain ⟨_, _, _, a₁, a₂⟩ := h; have := h₁ a₁; have := h₂ a₂; grind
  | ite b e₁ e₂ h₁ h₂ => obtain ⟨_, _, a₁, a₂⟩ := h; have := h₁ a₁; grind
  | case b e₁ x e₂ h₁ h₂ => obtain ⟨_, _, _, a₁, a₂⟩ := h; have := h₁ a₁; grind
  | _ => simp only [Expr.Ok] at h; grind

theorem Atom.fill_ok {a : Atom} (v : G d.val s) (b : d.label ≤ m) (h : a.Ok G (Γ.add x s m) t l) :
    (a.fill x d).Ok G Γ t l := by
  cases a with
  | data => exact h
  | name y =>
    obtain ⟨l', h, k⟩ := h
    simp only [Ctx.add, Atom.fill] at h ⊢
    split at h
    · rename_i e; cases h; simp only [e, ite_true]; exact ⟨v, by grind⟩
    · rename_i e; simp only [e, ite_false]; exact ⟨l', h, k⟩

-- Filling in a name with good data keeps an expression safe.
theorem Expr.fill_ok {e : Expr} (v : G d.val s) (b : d.label ≤ m) (h : e.Ok P me G (Γ.add x s m) κ t l κ') :
    (e.fill x d).Ok P me G Γ κ t l κ' := by
  have a {a : Atom} {t l} (h : a.Ok G (Γ.add x s m) t l) : (a.fill x d).Ok G Γ t l := Atom.fill_ok v b h
  induction e generalizing Γ κ t l κ' with
  | assign y e₁ e₂ h₁ h₂ =>
    obtain ⟨t₁, l₁, κ₁, a₁, a₂⟩ := h
    refine ⟨t₁, l₁, κ₁, h₁ a₁ a, ?_⟩
    split
    · rename_i e; cases e; rwa [Ctx.add_same] at a₂
    · rename_i e; rw [Ctx.add_swap _ (Ne.symm e)] at a₂; exact h₂ a₂ (Atom.fill_ok v b)
  | ite c e₁ e₂ h₁ h₂ =>
    obtain ⟨n, c, a₁, a₂⟩ := h
    exact ⟨n, a c, h₁ a₁ a, h₂ a₂ a⟩
  | case c e₁ y e₂ h₁ h₂ =>
    obtain ⟨t', n, c, a₁, a₂⟩ := h
    refine ⟨t', n, a c, h₁ a₁ a, ?_⟩
    split
    · rename_i e; cases e; rwa [Ctx.add_same] at a₂
    · rename_i e; rw [Ctx.add_swap _ (Ne.symm e)] at a₂; exact h₂ a₂ (Atom.fill_ok v b)
  | _ => simp only [Expr.Ok, Expr.Ok.tool, Expr.fill] at h ⊢; grind

/-! ## One move of one agent -/

def Ctx.empty : Ctx := fun _ => none

-- The expression that asks for `q`.
def Ask.expr : Ask → Expr
  | .think t d n => .think t (.data d) n
  | .use t d => .use t (.data d)
  | .approve t d => .approve t (.data d)
  | .spawn A d n => .spawn A (.data d) n
  | .send h m a => .send h (.data m) (.data a)
  | .stop a => .stop (.data a)
  | .giveUp => .giveUp
  | .test p d => .test p (.data d)
  | .verify q d => .verify q (.data d)
  | .commit g => .commit g
  | .reflect g => .reflect g
  | .self => .self
  | .offPlan .. => .atom (.name "")      -- an agent never asks for this itself

-- A safe expression is never stuck, and it stays safe.
theorem Expr.move_ok {e : Expr} (h : e.Ok P me (Good P H N) .empty κ t l κ') :
    match e.move with
    | .done d => Good P H N d.val t ∧ d.label ≤ l
    | .step why e' => e'.Ok P me (Good P H N) .empty (κ.join why) t l κ'
    | .ask q next => ∃ s m, q.expr.Ok P me (Good P H N) .empty κ s m κ ∧
        ∀ G', (∀ v t, Good P H N v t → G' v t) → ∀ d : Data, G' d.val s → d.label ≤ m →
          (next d).Ok P me G' .empty κ t l κ'
    | .stuck => False := by
  have no {x t l} : ¬ Atom.Ok (Good P H N) .empty t l (.name x) := by simp [Atom.Ok, Ctx.empty]
  have le := h.le
  have r : κ ≤ κ := by grind
  -- Most expressions ask for one thing, and the answer is the result.
  have one {q : Ask} (k : q.expr.Ok P me (Good P H N) .empty κ t l κ) :
      ∃ s m, q.expr.Ok P me (Good P H N) .empty κ s m κ ∧
        ∀ G', (∀ v t, Good P H N v t → G' v t) → ∀ d : Data, G' d.val s → d.label ≤ m →
          (Expr.atom (.data d)).Ok P me G' .empty κ t l κ' :=
    ⟨t, l, k, fun _ _ _ g k => ⟨⟨g, k⟩, le⟩⟩
  induction e generalizing κ t l κ' with
  | atom a => cases a with | name => exact no h.1 | data => exact h.1
  | assign x e₁ e₂ h₁ _ =>
    obtain ⟨t₁, l₁, κ₁, a₁, a₂⟩ := h
    have k := a₁.le
    have := h₁ a₁ k r (fun k' => ⟨_, _, k', fun _ _ _ g m => ⟨⟨g, m⟩, k⟩⟩)
    simp only [Expr.move]
    split at this <;> simp only [*]
    · exact (Expr.fill_ok this.1 this.2 a₂).grow (fun _ _ g => g) (by grind)
    · exact ⟨_, _, _, this, a₂⟩
    · obtain ⟨s, m, q, n⟩ := this
      exact ⟨s, m, q, fun G' g d v k => ⟨_, _, _, n G' g d v k, a₂.grow g (by grind)⟩⟩
  | ite a e₁ e₂ =>
    obtain ⟨m, a', a₁, a₂⟩ := h
    cases a with
    | name => exact no a'
    | data d =>
      obtain ⟨v, k⟩ := d
      obtain ⟨g, k'⟩ := a'
      cases g
      simp only [Expr.move]
      split
      · exact a₁.grow (fun _ _ g => g) (by grind)
      · exact a₂.grow (fun _ _ g => g) (by grind)
  | case a e₁ x e₂ =>
    obtain ⟨s, m, a', a₁, a₂⟩ := h
    cases a with
    | name => exact no a'
    | data d =>
      obtain ⟨v, k⟩ := d
      obtain ⟨g, k'⟩ := a'
      have k' : k ≤ m := k'
      cases g with
      | none => exact a₁.grow (fun _ _ g => g) (by grind)
      | some g => exact (Expr.fill_ok (d := ⟨_, k⟩) g k' a₂).grow (fun _ _ g => g) (by grind)
  | pair a b =>
    obtain ⟨_, _, _, _, a', b', rfl, k, _⟩ := h
    cases a <;> cases b <;> first | exact (no a').elim | exact (no b').elim | skip
    have := a'.2; have := b'.2
    exact ⟨.pair a'.1 b'.1, by simp only; grind⟩
  | first a | second a =>
    obtain ⟨_, a', _⟩ := h
    cases a with
    | name => exact no a'
    | data d => obtain ⟨v, k⟩ := d; obtain ⟨g, k'⟩ := a'; cases g; exact ⟨by assumption, k'⟩
  | some a =>
    obtain ⟨_, a', rfl, _⟩ := h
    cases a with | name => exact no a' | data d => exact ⟨.some a'.1, a'.2⟩
  | send h' a b =>
    obtain ⟨_, _, _, _, _, b', _, _, a', _⟩ := id h
    cases a <;> cases b <;> first | exact (no a').elim | exact (no b').elim | skip
    exact one (by simp only [Ask.expr, Expr.Ok] at h ⊢; grind)
  | self | giveUp | commit | reflect => exact one (by simp only [Ask.expr, Expr.Ok] at h ⊢; grind)
  | think _ a | use _ a | approve _ a | spawn _ a | stop a | test _ a | verify _ a =>
    cases a with
    | name => simp [Expr.Ok, Expr.Ok.tool, no] at h
    | data d => exact one (by simp only [Ask.expr, Expr.Ok] at h ⊢; grind)

/-! ## The checker -/

@[simp] theorem bind_ok {x : Except String α} {f : α → Except String β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

@[simp] theorem map_ok {x : Except String α} {f : α → β} : (f <$> x) = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Functor.map, Except.map]

@[simp] theorem pure_ok {a b : α} : (pure a : Except String α) = .ok b ↔ a = b := by simp [pure, Except.pure]

@[simp] theorem need_ok : need c m = .ok u ↔ c = true := by cases c <;> simp [need]

@[simp] theorem find_ok {x : Option α} : find what name x = .ok a ↔ x = some a := by cases x <;> simp [find]

theorem type_good (v : Val) (h : v.type = .ok t) : Good P H N v t := by
  induction v generalizing t with
  | pair v w hv hw => simp [Val.type] at h; obtain ⟨_, a, _, b, rfl⟩ := h; exact .pair (hv a) (hw b)
  | some v hv => simp [Val.type] at h; obtain ⟨_, a, rfl⟩ := h; exact .some (hv a)
  | unit => cases h; exact .unit
  | bool => cases h; exact .bool
  | num => cases h; exact .num
  | text => cases h; exact .text
  | _ => simp [Val.type] at h

theorem Atom.check_ok {a : Atom} (h : a.check Γ = .ok (t, l)) : a.Ok (Good P H N) (Γ.lookup ·) t l := by
  cases a with
  | name x => simp [Atom.check] at h; exact ⟨l, h, by grind⟩
  | data d => simp [Atom.check] at h; obtain ⟨_, a, rfl, rfl⟩ := h; exact ⟨type_good _ a, by grind⟩

theorem Atom.Ok.up {a : Atom} (h : a.Ok G Γ t l) (k : l ≤ l₂) : a.Ok G Γ t l₂ := by
  cases a with
  | name => obtain ⟨m, a, b⟩ := h; exact ⟨m, a, by grind⟩
  | data => exact ⟨h.1, by have := h.2; grind⟩

-- The same with a higher label for the answer, and a higher reason after it.
theorem Expr.Ok.up {e : Expr} (h : e.Ok P me G Γ κ t l κ') (k : l ≤ l₂) (k' : κ' ≤ κ₂) : e.Ok P me G Γ κ t l₂ κ₂ := by
  induction e generalizing Γ κ t l κ' with
  | assign x e₁ e₂ h₁ h₂ => obtain ⟨_, _, _, a₁, a₂⟩ := h; exact ⟨_, _, _, a₁, h₂ a₂ k k'⟩
  | ite b e₁ e₂ h₁ h₂ => obtain ⟨_, b, a₁, a₂⟩ := h; exact ⟨_, b, h₁ a₁ k k', h₂ a₂ k k'⟩
  | case b e₁ x e₂ h₁ h₂ => obtain ⟨_, _, b, a₁, a₂⟩ := h; exact ⟨_, _, b, h₁ a₁ k k', h₂ a₂ k k'⟩
  | atom a => exact ⟨h.1.up k, by have := h.2; grind⟩
  | first a | second a => obtain ⟨s, a, b⟩ := h; exact ⟨s, a.up k, by grind⟩
  | some a => obtain ⟨s, a, b, c⟩ := h; exact ⟨s, a.up k, b, by grind⟩
  | _ => simp only [Expr.Ok] at h ⊢; grind

theorem lookup_add (Γ : Names) : (List.lookup · ((x, t, l) :: Γ)) = Ctx.add (Γ.lookup ·) x t l := by
  funext y; simp only [List.lookup, Ctx.add]; grind

-- What the checker accepts is safe.
theorem Expr.check_ok {e : Expr} {Γ : Names} (names : ∀ A ∈ P.agents, A.name ≠ "sender")
    (h : e.check P me Γ κ = .ok (t, l, κ')) (g : e.givesUp P = true → Tells P me κ') :
    e.Ok P me (Good P H N) (Γ.lookup ·) κ t l κ' := by
  have a {a : Atom} {t l} (h : a.check Γ = .ok (t, l)) : a.Ok (Good P H N) (Γ.lookup ·) t l := Atom.check_ok h
  have r {κ : Label} : κ ≤ κ := by grind
  have goals : P.goals ≠ [] → (!P.goals.isEmpty) = true := by simp
  have called {A : String} {B : Agent} (h : P.agents.find? (·.name = A) = .some B) : B.name = A ∧ A ≠ "sender" := by
    have n : B.name = A := by simpa using List.find?_some h
    exact ⟨n, n ▸ names B (List.mem_of_find?_eq_some h)⟩
  induction e generalizing Γ κ t l κ' with
  | assign x e₁ e₂ h₁ h₂ =>
    simp [Expr.check] at h
    obtain ⟨t₁, l₁, κ₁, a₁, a₂⟩ := h
    simp [Expr.givesUp] at g
    have b₂ := h₂ a₂ (fun k => g (.inr k)) Atom.check_ok
    have b₁ := h₁ a₁ (fun k => (g (.inl k)).le b₂.le) Atom.check_ok
    rw [lookup_add] at b₂
    exact ⟨_, _, _, b₁, b₂⟩
  | ite b e₁ e₂ h₁ h₂ =>
    simp [Expr.check] at h
    obtain ⟨_, m, b, rfl, t₁, l₁, κ₁, a₁, t₂, l₂, κ₂, a₂, rfl, rfl, rfl, rfl⟩ := h
    simp [Expr.givesUp] at g
    have b₁ := h₁ a₁ (fun k => (g (.inl k)).le (by grind)) Atom.check_ok
    have b₂ := h₂ a₂ (fun k => (g (.inr k)).le (by grind)) Atom.check_ok
    exact ⟨m, a b, b₁.up (by grind) (by grind), b₂.up (by grind) (by grind)⟩
  | case b e₁ x e₂ h₁ h₂ =>
    simp [Expr.check] at h
    obtain ⟨s, m, b, h⟩ := h
    split at h <;> simp at h
    obtain ⟨t₁, l₁, κ₁, a₁, t₂, l₂, κ₂, a₂, rfl, rfl, rfl, rfl⟩ := h
    simp [Expr.givesUp] at g
    have b₁ := h₁ a₁ (fun k => (g (.inl k)).le (by grind)) Atom.check_ok
    have b₂ := h₂ a₂ (fun k => (g (.inr k)).le (by grind)) Atom.check_ok
    rw [lookup_add] at b₂
    exact ⟨_, m, a b, b₁.up (by grind) (by grind), b₂.up (by grind) (by grind)⟩
  | atom b => simp [Expr.check] at h; obtain ⟨_, _, b, rfl, rfl, rfl⟩ := h; exact ⟨a b, r⟩
  | pair b c =>
    simp [Expr.check] at h
    obtain ⟨_, m, b, _, n, c, rfl, rfl, rfl⟩ := h
    exact ⟨_, _, m, n, a b, a c, rfl, r, r⟩
  | first b | second b =>
    simp [Expr.check] at h
    obtain ⟨_, m, b, h⟩ := h
    split at h <;> simp at h
    rename_i e
    cases e
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, a b, r⟩
  | some b => simp [Expr.check] at h; obtain ⟨_, _, b, rfl, rfl, rfl⟩ := h; exact ⟨_, a b, rfl, r⟩
  | self => simp [Expr.check] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, r, r⟩
  | giveUp => simp [Expr.check] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨g rfl, rfl, r, r⟩
  | commit c | reflect c =>
    simp only [Expr.check, bind_ok, find_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨_, h, rfl, rfl, rfl⟩ := h
    exact ⟨⟨_, h⟩, rfl, r, r⟩
  | think s b n =>
    simp [Expr.check] at h
    obtain ⟨_, m, b, k, rfl, rfl, rfl⟩ := h
    exact ⟨_, m, a b, k, rfl, r, r, fun p => g (goals p)⟩
  | use u b =>
    simp [Expr.check, Expr.check.tool] at h
    obtain ⟨u', f, i, _, m, b, rfl, k, rfl, rfl, rfl⟩ := h
    exact ⟨_, m, ⟨f, i, a b⟩, k, rfl, r, r, fun p => g (goals p)⟩
  | approve u b =>
    simp [Expr.check, Expr.check.tool] at h
    obtain ⟨u', f, i, _, m, b, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨_, m, ⟨f, i, a b⟩, rfl, r, r, fun p => g (goals p)⟩
  | test p b =>
    simp [Expr.check] at h
    obtain ⟨_, f, _, m, b, rfl, rfl, rfl, rfl⟩ := h
    have n := List.find?_some f
    simp at n
    exact ⟨_, m, f, a b, by rw [n], r, r⟩
  | verify q b =>
    simp [Expr.check] at h
    obtain ⟨_, f, _, m, b, rfl, rfl, rfl, rfl⟩ := h
    have n := List.find?_some f
    simp at n
    exact ⟨_, m, f, by simpa using a b, by rw [n], r, r⟩
  | stop b =>
    simp [Expr.check] at h
    obtain ⟨_, m, b, h⟩ := h
    split at h <;> simp at h
    rename_i e
    cases e
    obtain ⟨_, f, _, rfl, rfl, rfl⟩ := h
    exact ⟨_, m, a b, (called f).2, rfl, r, r⟩
  | spawn A b n =>
    simp [Expr.check] at h
    obtain ⟨B, f, _, m, b, rfl, k, k', _, rfl, rfl, rfl⟩ := h
    exact ⟨B, m, f, a b, k, k', by rw [(called f).1], r, r, fun p => g (goals p)⟩
  | send c b d =>
    simp [Expr.check] at h
    obtain ⟨_, n, d, h⟩ := h
    split at h <;> simp at h
    rename_i e
    cases e
    obtain ⟨B, f, h', f', _, m, b, rfl, k, k', rfl, rfl, rfl⟩ := h
    exact ⟨_, B, h', m, n, a d, f, f', a b, k, k', (called f).2, rfl, r, r, fun p => g (goals p)⟩

-- Why a handler of `A` may run: for most, what may start `A`. For `on failed`, what made the helper give up.
def Handler.why (P : Program) (A : Agent) (h : Handler) : Label :=
  if P.agents.any (h.name = failed ·.name) then h.inputLabel else A.reason

-- What the checker makes sure of, for the whole program. `G` says which values are good.
structure Program.Safe (P : Program) : Prop where
  main : ∃ A, P.agents.find? (·.name = "main") = some A ∧ A.input = .unit
  name : ∀ A ∈ P.agents, A.name ≠ "sender"
  param : ∀ A ∈ P.agents, A.param ≠ "sender"
  inputs : ∀ q ∈ P.reviews, ∃ params, P.inputs q.rule = some params
  goal : ∀ g ∈ P.goals, ∀ r ∈ P.rules, r.name ≠ g.name
  body : ∀ A ∈ P.agents, ∀ H N, ∃ t l κ, A.body.Ok P A (Good P H N) (Ctx.empty.add A.param A.input A.inputLabel) A.reason t l κ
  handler : ∀ A ∈ P.agents, ∀ h ∈ A.handlers, ∀ H N, ∃ t l κ, h.body.Ok P A (Good P H N)
    (((Ctx.empty.add A.param A.input A.inputLabel).add "sender" (.agent "sender") (h.why P A)).add h.param h.input h.inputLabel)
    (h.why P A) t l κ

@[simp] theorem inside_ok : inside p x = .ok u ↔ ∃ a, x = .ok a := by cases x <;> simp [inside]

theorem for_ok {f : α → PUnit → Except String (ForInStep PUnit)} (l : List α)
    (h : forIn l PUnit.unit f = .ok u)
    (g : ∀ a s, f a PUnit.unit = .ok s → s = .yield PUnit.unit := by intro _ _ h; simp only [bind_ok, pure_ok] at h; grind) :
    ∀ a ∈ l, f a PUnit.unit = .ok (.yield PUnit.unit) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forIn_cons, bind_ok] at h
    obtain ⟨s, k, h⟩ := h
    have := g _ _ k
    subst this
    intro b m
    cases m with
    | head => exact k
    | tail _ m => exact ih h b m

theorem Agent.work_ok (names : ∀ A ∈ P.agents, A.name ≠ "sender") (h : Agent.check.work P A place Γ κ e = .ok ()) (H N) :
    ∃ t l κ', e.Ok P A (Good P H N) (Γ.lookup ·) κ t l κ' := by
  simp only [Agent.check.work, inside_ok, bind_ok] at h
  obtain ⟨_, ⟨t, l, κ'⟩, c, h⟩ := h
  refine ⟨t, l, κ', Expr.check_ok names c fun g S s h' m n => ?_⟩
  obtain ⟨_, h, _⟩ := h
  have := (for_ok _ h) S s
  simp only [bind_ok] at this
  obtain ⟨_, this, _⟩ := this
  have := (for_ok _ this) h' m
  simp [g, n] at this
  exact this

theorem Agent.check_ok {P : Program} {A : Agent} (names : ∀ A ∈ P.agents, A.name ≠ "sender") (h : A.check P = .ok ()) (H N) :
    (∃ t l κ, A.body.Ok P A (Good P H N) (Ctx.empty.add A.param A.input A.inputLabel) A.reason t l κ) ∧
    ∀ h ∈ A.handlers, ∃ t l κ, h.body.Ok P A (Good P H N)
      (((Ctx.empty.add A.param A.input A.inputLabel).add "sender" (.agent "sender") (h.why P A)).add h.param h.input h.inputLabel)
      (h.why P A) t l κ := by
  have empty : (List.lookup · ([] : Names)) = Ctx.empty := rfl
  simp only [Agent.check, bind_ok] at h
  obtain ⟨_, b, _, l, _⟩ := h
  constructor
  · have := Agent.work_ok names b H N
    rwa [lookup_add, empty] at this
  · intro h m
    have := (for_ok _ l) h m
    simp only [bind_ok] at this
    obtain ⟨_, this, _⟩ := this
    have := Agent.work_ok names this H N
    rwa [lookup_add, lookup_add, lookup_add, empty] at this

theorem Program.check_ok {P : Program} (h : P.check = .ok ()) : P.Safe := by
  simp only [Program.check, bind_ok, find_ok, need_ok] at h
  obtain ⟨main, m, _, i, _, _, _, r, _, g, _, a, _⟩ := h
  have a := for_ok _ a
  simp at a
  have names : ∀ A ∈ P.agents, A.name ≠ "sender" := fun A m => (a A m).1.1
  constructor
  · exact ⟨main, m, by simpa using i⟩
  · exact names
  · exact fun A m => (a A m).1.2
  · intro q m
    have := (for_ok _ r) q m
    simp at this
    obtain ⟨_, p, h, _⟩ := this
    exact ⟨p, h⟩
  · intro g' m r m'
    have := (for_ok _ g) g' m
    simp at this
    grind
  · exact fun A m H N => (a A m).2.elim fun _ c => (Agent.check_ok names c H N).1
  · exact fun A m h m' H N => (a A m).2.elim fun _ c => (Agent.check_ok names c H N).2 h m'

end mitra
