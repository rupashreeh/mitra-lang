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

def Atom.check (Γ : Names) : Atom → Except String (Ty × Label)
  | .name x => find "value" x (Γ.lookup x)
  | .data d => return (← d.val.type, d.label)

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
    return (.option (.agent A.name), κ, κ)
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

def Agent.check (P : Program) (A : Agent) : Except String Unit := do
  let Γ : Names := [(A.param, A.input, A.inputLabel)]
  inside s!"agent {A.name}" (A.body.check P A Γ A.reason)
  for h in A.handlers do
    inside s!"agent {A.name}, on {h.name}" <|
      h.body.check P A ((h.param, h.input, h.inputLabel) :: ("sender", .agent "sender", A.reason) :: Γ) A.reason
where
  inside {α} (place : String) (x : Except String α) : Except String Unit :=
    match x with | .ok _ => .ok () | .error e => .error s!"{place}: {e}"

def Program.check (P : Program) : Except String Unit := do
  let main ← find "agent" "main" (P.agents.find? (·.name = "main"))
  need (main.input = .unit) "main can't have an input"
  for A in P.agents do A.check P

end mitra
