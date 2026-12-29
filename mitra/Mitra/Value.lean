/-
Copyright (c) 2026 RUPASHREE RANGAIYENGAR. Released under the MIT license, as described in the file LICENSE.
Authors: RUPASHREE RANGAIYENGAR
-/

import Mitra.Label
namespace mitra

-- T ::= unit | bool | num | text | (T, T) | option T
inductive Ty where
  | unit | bool | num | text
  | pair (a b : Ty)
  | option (a : Ty)
  | agent (msg : Ty) (accepts : Label)
deriving Repr, DecidableEq

-- v ::= () | true | false | n | s | (v, v) | none | some v
inductive Val where
  | unit
  | bool (b : Bool)
  | num (n : Nat)
  | text (s : String)
  | pair (v w : Val)
  | none
  | some (v : Val)
  | address (n : Nat)
deriving Repr, DecidableEq

-- Does this value have this type?
def Val.hasTy : Val → Ty → Bool
  | .unit, .unit | .bool _, .bool | .num _, .num | .text _, .text => true
  | .pair v w, .pair a b => v.hasTy a && w.hasTy b
  | .none, .option _ => true
  | .some v, .option a => v.hasTy a
  | _, _ => false

structure Data where
    val : Val
    label : Label
deriving Repr, DecidableEq


end mitra
