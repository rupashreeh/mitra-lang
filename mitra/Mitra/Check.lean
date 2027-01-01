/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- The checker: is this program safe to run?
import Mitra.Program

namespace mitra

def Ty.show : Ty → String
  | .unit => "Unit" | .bool => "Bool" | .num => "Number" | .text => "Text"
  | .pair a b => s!"({a.show}, {b.show})"
  | .option a => s!"{a.show}?"
  | .agent A => A
  | .checked p => s!"checked {p}"
  | .verified q => s!"verified {q}"

def Label.show (l : Label) : String :=
  match l.untrusted, l.secret with
  | false, false => "clean" | true, false => "untrusted"
  | false, true => "private" | true, true => "untrusted private"

-- What the names mean: each has a type and a label.
abbrev Names := List (String × Ty × Label)

def need (ok : Bool) (message : String) : Except String Unit :=
  if ok then .ok () else .error message

def find (what name : String) (x : Option α) : Except String α :=
  match x with | some x => .ok x | none => .error s!"there is no {what} named {name}"

-- A value written in the program is clean.
def Val.type : Val → Except String Ty
  | .unit => .ok .unit | .bool _ => .ok .bool | .num _ => .ok .num | .text _ => .ok .text
  | .pair v w => return .pair (← v.type) (← w.type)
  | .some v => return .option (← v.type)
  | .none => .error "Mitra can't tell what kind of nothing this is"
  | .address _ => .error "a program can't make up an address"
  | .checked .. => .error "only a check can make a checked value"
  | .verified .. => .error "only a review can make a verified value"

def Atom.check (Γ : Names) : Atom → Except String (Ty × Label)
  | .name x => find "value" x (Γ.lookup x)
  | .data d => return (← d.val.type, d.label)

-- Can this give up? If the program has goals, the owner can also say no to a step, and that ends the work.
def Expr.givesUp (P : Program) : Expr → Bool
  | .giveUp => true
  | .think .. | .use .. | .approve .. | .spawn .. | .send .. => !P.goals.isEmpty
  | .assign _ e₁ e₂ | .ite _ e₁ e₂ | .case _ e₁ _ e₂ => e₁.givesUp P || e₂.givesUp P
  | _ => false

def Agent.givesUp (P : Program) (A : Agent) : Bool := A.body.givesUp P || A.handlers.any (·.body.givesUp P)

-- Γ; κ ⊢ e : T^L; κ'     `me` is the agent that runs `e`
def Expr.check (P : Program) (me : Agent) (Γ : Names) (κ : Label) : Expr → Except String (Ty × Label × Label)
  | .atom a => do let (t, l) ← a.check Γ; return (t, l, κ)
  | .assign x e₁ e₂ => do
    let (t, l, κ) ← e₁.check P me Γ κ
    e₂.check P me ((x, t, l) :: Γ) κ
  | .ite a e₁ e₂ => do
    let (t, l) ← a.check Γ
    need (t = .bool) s!"if needs a Bool, but this is {t.show}"
    let (t₁, l₁, κ₁) ← e₁.check P me Γ (κ.join l)
    let (t₂, l₂, κ₂) ← e₂.check P me Γ (κ.join l)
    need (t₁ = t₂) s!"one side gives {t₁.show} and the other {t₂.show}"
    return (t₁, l₁.join l₂, κ₁.join κ₂)
  | .case a e₁ x e₂ => do
    let (t, l) ← a.check Γ
    let .option t := t | throw s!"this is always there, so `else` isn't needed: {t.show}"
    let (t₁, l₁, κ₁) ← e₁.check P me Γ (κ.join l)
    let (t₂, l₂, κ₂) ← e₂.check P me ((x, t, l) :: Γ) (κ.join l)
    need (t₁ = t₂) s!"one side gives {t₁.show} and the other {t₂.show}"
    return (t₁, l₁.join l₂, κ₁.join κ₂)
  | .pair a b => do
    let (t₁, l₁) ← a.check Γ
    let (t₂, l₂) ← b.check Γ
    return (.pair t₁ t₂, l₁.join l₂, κ)
  | .first a => do
    let (.pair t _, l) ← a.check Γ | throw "first needs a pair"
    return (t, l, κ)
  | .second a => do
    let (.pair _ t, l) ← a.check Γ | throw "second needs a pair"
    return (t, l, κ)
  | .some a => do let (t, l) ← a.check Γ; return (.option t, l, κ)
  | .self => return (.agent me.name, κ, κ)
  | .think t a _ => do
    let (_, l) ← a.check Γ
    let l := κ.join l
    need (l.allowed P.model) s!"the AI may not see {l.show} data"
    return (.option t, l, κ)
  | .use t a => do
    let (tool, l) ← tool t a
    need (l.allowed tool.accepts) s!"{t} doesn't accept {l.show} data. To ask the owner first, write: approve use {t}"
    return (.option tool.output, l.join tool.returns, κ)
  | .approve t a => do
    let (tool, l) ← tool t a
    return (.option tool.output, l.join tool.returns, κ)
  | .spawn A a _ => do
    let A ← find "agent" A (P.agents.find? (·.name = A))
    let (t, l) ← a.check Γ
    need (t = A.input) s!"{A.name} needs {A.input.show}, but this is {t.show}"
    need ((κ.join l).allowed A.inputLabel) s!"{A.name} doesn't accept {(κ.join l).show} data"
    need (κ.allowed A.reason) s!"{κ.show} data may not decide to start {A.name}"
    need (!A.givesUp P || me.handlers.any (·.name = failed A.name))
      s!"{A.name} can give up, so say what to do then: on failed(a: {A.name}) \{ }"
    return (.option (.agent A.name), κ, κ)
  | .stop a => do
    let (.agent A, l) ← a.check Γ | throw "stop needs an agent"
    let A ← find "agent" A (P.agents.find? (·.name = A))
    need ((κ.join l).allowed A.reason) s!"{(κ.join l).show} data may not decide to stop {A.name}"
    return (.unit, κ, κ)
  | .giveUp => return (.unit, κ, κ)
  | .verify q a => do
    let q ← find "review" q (P.reviews.find? (·.name = q))
    let (t, l) ← a.check Γ
    let needed := if q.params.isEmpty then Ty.checked q.rule else .pair (.checked q.rule) (inputType q.params)
    need (t = needed) s!"{q.name} needs {needed.show}, but this is {t.show}"
    return (.option (.verified q.name), κ.join l, κ)
  | .commit g => do
    let _ ← find "goal" g (P.goals.find? (·.name = g))
    return (.unit, κ, κ)
  | .reflect g => do
    let _ ← find "goal" g (P.goals.find? (·.name = g))
    return (.option (.checked g), κ, κ)
  | .test p a => do
    let p ← find "check" p (P.rules.find? (·.name = p))
    let (t, l) ← a.check Γ
    need (t = inputType p.params) s!"{p.name} needs {(inputType p.params).show}, but this is {t.show}"
    return (.option (.checked p.name), κ.join l, κ)
  | .send h m a => do
    let (.agent A, la) ← a.check Γ | throw "send needs an agent to send to"
    let A ← find "agent" A (P.agents.find? (·.name = A))
    let h ← find s!"handler in {A.name}" h (A.handlers.find? (·.name = h))
    let (t, l) ← m.check Γ
    let why := κ.join la
    need (t = h.input) s!"{h.name} needs {h.input.show}, but this is {t.show}"
    need ((why.join l).allowed h.inputLabel) s!"{h.name} doesn't accept {(why.join l).show} data"
    need (why.allowed A.reason) s!"{why.show} data may not decide to send to {A.name}"
    return (.unit, κ, κ)
where
  tool (t : String) (a : Atom) : Except String (Tool × Label) := do
    let tool ← find "tool" t (P.tools.find? (·.name = t))
    need (me.uses.contains t) s!"{me.name} may not use {t}. Add it after `uses`"
    let (ty, l) ← a.check Γ
    need (ty = tool.input) s!"{t} needs {tool.input.show}, but this is {ty.show}"
    return (tool, κ.join l)

def inside (place : String) (x : Except String α) : Except String Unit :=
  match x with | .ok _ => .ok () | .error e => .error s!"{place}: {e}"

-- Does the condition of a rule make sense? `Γ` gives the types of its inputs.
def Cond.check (Γ : List (String × Ty)) : Cond → Except String Unit
  | .more a b => do need ((← type a) = .num && (← type b) = .num) "> and < compare two numbers"
  | .same a b => do need ((← type a) = (← type b)) "is compares two things of the same type"
  | .contains a b => do need ((← type a) = .text && (← type b) = .text) "contains looks for a text in a text"
  | .and c d | .or c d => do c.check Γ; d.check Γ
  | .not c => c.check Γ
where
  type : Atom → Except String Ty
    | .name x => find "value" x (Γ.lookup x)
    | .data d => d.val.type

-- Does every step of a plan exist?
def Action.check (P : Program) : Action → Except String Unit
  | .think => .ok ()
  | .use t | .approve t => need (P.tools.any (·.name = t)) s!"there is no tool named {t}"
  | .spawn A => need (P.agents.any (·.name = A)) s!"there is no agent named {A}"
  | .send h => need (P.agents.any (·.handlers.any (·.name = h))) s!"there is no handler named {h}"

def Agent.check (P : Program) (A : Agent) : Except String Unit := do
  let Γ : Names := [(A.param, A.input, A.inputLabel)]
  work s!"agent {A.name}" Γ A.reason A.body
  for h in A.handlers do
    -- When a helper gives up, the reason is whatever made it give up.
    let κ := if P.agents.any (h.name = failed ·.name) then h.inputLabel else A.reason
    work s!"agent {A.name}, on {h.name}" ((h.param, h.input, h.inputLabel) :: ("sender", .agent "sender", κ) :: Γ) κ h.body
where
  work (place : String) (Γ : Names) (κ : Label) (e : Expr) : Except String Unit := inside place do
    let (_, _, κ) ← e.check P A Γ κ
    -- If it can give up, whoever supervises `A` must accept the reason.
    for S in P.agents do for h in S.handlers do
      need (!e.givesUp P || h.name ≠ failed A.name || κ.allowed h.inputLabel)
        s!"{κ.show} data can make {A.name} give up, so {S.name} needs: on failed({h.param}: {A.name} {κ.show})"
      need (h.name ≠ failed A.name || h.input = .agent A.name) s!"on failed needs the agent {A.name}"

def Program.check (P : Program) : Except String Unit := do
  let main ← find "agent" "main" (P.agents.find? (·.name = "main"))
  need (main.input = .unit) "main can't have an input"
  for p in P.rules do inside s!"check {p.name}" (p.cond.check p.params)
  for q in P.reviews do inside s!"review {q.name}" do
    let params ← find "check or goal" q.rule (P.inputs q.rule)
    need (!q.params.isEmpty || P.goals.any (·.name = q.rule)) "a review of an answer needs evidence of its own"
    q.cond.check (params ++ q.params)
  for g in P.goals do inside s!"goal {g.name}" do
    need (!P.rules.any (·.name = g.name)) "a check has the same name"
    for s in g.plan do s.check P
  for A in P.agents do
    need (A.name ≠ "sender" && A.param ≠ "sender") "sender is Mitra's own word for who sent a message. Choose another name"
    A.check P

end mitra
