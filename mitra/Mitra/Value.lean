/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- Types and values.
import Mitra.Label

namespace mitra

-- T ::= unit | bool | num | text | (T, T) | option T | agent A | checked p | verified q
inductive Ty where
  | unit | bool | num | text
  | pair (a b : Ty)
  | option (a : Ty)
  | agent (A : String)
  | checked (p : String)      -- an answer that passed the check `p`
  | verified (q : String)     -- an answer that another agent reviewed with `q`
deriving Repr, DecidableEq

-- v ::= () | true | false | n | s | (v, v) | none | some v | address | checked p v | verified q v
inductive Val where
  | unit
  | bool (b : Bool)
  | num (n : Nat)
  | text (s : String)
  | pair (v w : Val)
  | none
  | some (v : Val)
  | address (n : Nat)
  | checked (p : String) (who : Nat) (v : Val)   -- `who` is the agent that checked it
  | verified (q : String) (v : Val)
deriving Repr, DecidableEq

-- Does this answer from outside have this type? Nobody outside can make an address, or a checked or verified value.
def Val.hasTy : Val → Ty → Bool
  | .unit, .unit | .bool _, .bool | .num _, .num | .text _, .text => true
  | .pair v w, .pair a b => v.hasTy a && w.hasTy b
  | .none, .option _ => true
  | .some v, .option a => v.hasTy a
  | _, _ => false

-- Data in a running program: a value and its label.
structure Data where
  val : Val
  label : Label
deriving Repr, DecidableEq

end mitra
