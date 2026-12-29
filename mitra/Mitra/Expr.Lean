/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
-/
import Mitra.Value
namespace mitra

inductive Atom where
  | name (x : String)
  | data (d : Data)
deriving Repr

inductive Expr where
  | atom (a : Atom)                                  -- a
  | assign (x : String) (e₁ e₂ : Expr)               -- let x = e₁ in e₂
  | ite (a : Atom) (e₁ e₂ : Expr)                    -- if a then e₁ else e₂
  | case (a : Atom) (e₁ : Expr) (x : String) (e₂ : Expr)  -- case a of none => e₁, some x => e₂
  | pair (a b : Atom)                                -- (a, b)
  | first (a : Atom)                                 -- first a
  | second (a : Atom)                                -- second a
  | some (a : Atom)                                  -- some a
  | spawn (A : String) (a : Atom) (budget : Nat)     -- spawn A a budget n
  | send (h : String)(message target : Atom)                     -- send a to a
  | receive                                          -- receive
  | self                                             -- self: my own address
  | think (T : Ty) (a : Atom) (cap : Nat)            -- think[T] a cap n
  | use (t : String) (a : Atom)                      -- use t a
  | approve (t : String) (a : Atom)                  -- approve use t a
deriving Repr


end mitra
