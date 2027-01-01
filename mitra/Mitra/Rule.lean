/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- Rules: what an answer must pass before it can be used.
import Mitra.Expr

namespace mitra

-- c ::= a > a | a is a | a contains a | c and c | c or c | not c
inductive Cond where
  | more (a b : Atom)
  | same (a b : Atom)
  | contains (a b : Atom)
  | and (c d : Cond)
  | or (c d : Cond)
  | not (c : Cond)
deriving Repr

-- check p(x : T, ...) = c
structure Rule where
  name : String
  params : List (String × Ty)
  cond : Cond
deriving Repr

-- review q of p(y : T, ...) = c      the rule of a second agent. `p` is a check, or a goal
structure Review where
  name : String
  rule : String
  params : List (String × Ty)
  cond : Cond
deriving Repr

-- Two or more inputs are one pair: (T, (T, T)).
def inputType : List (String × Ty) → Ty
  | [] => .unit
  | [(_, t)] => t
  | (_, t) :: rest => .pair t (inputType rest)

-- Give each name its part of the input.
def inputValues : List (String × Ty) → Val → List (String × Val)
  | [(x, _)], v => [(x, v)]
  | (x, _) :: rest, .pair v w => (x, v) :: inputValues rest w
  | _, _ => []

def Atom.value (Γ : List (String × Val)) : Atom → Option Val
  | .name x => Γ.lookup x
  | .data d => d.val

-- Is the condition true? The checker makes sure that it makes sense.
def Cond.holds (Γ : List (String × Val)) : Cond → Bool
  | .more a b => match a.value Γ, b.value Γ with
    | some (.num m), some (.num n) => m > n
    | _, _ => false
  | .same a b => a.value Γ == b.value Γ
  | .contains a b => match a.value Γ, b.value Γ with
    | some (.text s), some (.text t) => s.contains t
    | _, _ => false
  | .and c d => c.holds Γ && d.holds Γ
  | .or c d => c.holds Γ || d.holds Γ
  | .not c => !c.holds Γ

-- Does `v` pass the rule?
def Rule.passes (p : Rule) (v : Val) : Bool :=
  p.cond.holds (inputValues p.params v)

-- Does `v`, with the inputs `params`, pass the review, with the reviewer's own evidence `w`?
def Review.passes (q : Review) (params : List (String × Ty)) (v w : Val) : Bool :=
  q.cond.holds (inputValues params v ++ inputValues q.params w)

end mitra
