/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- Programs. The tools, the agents and the AI.
import Mitra.Rule
import Mitra.Goal

namespace mitra

-- tool t(T) -> T accepts L returns L
structure Tool where
  name : String
  input : Ty
  output : Ty := .unit
  accepts : Label := .clean
  returns : Label := .both
deriving Repr

-- on h(x : T L) { e }     inside e, the name `sender` is the agent that sent the message
structure Handler where
  name : String
  param : String
  input : Ty
  inputLabel : Label := .clean
  body : Expr
deriving Repr

-- The handler for when a helper `A` gives up. The space keeps it apart: no `send` can name it.
def failed (A : String) : String := "failed " ++ A

-- agent A(x : T L) uses t, ... when L { e  on h(x : T L) { e } ... }
structure Agent where
  name : String
  param : String
  input : Ty
  inputLabel : Label := .clean
  uses : List String := []
  reason : Label := .clean
  body : Expr
  handlers : List Handler := []
deriving Repr

-- program ::= tool* rule* review* goal* agent* model accepts L
structure Program where
  tools : List Tool
  rules : List Rule := []
  reviews : List Review := []
  goals : List Goal := []
  agents : List Agent
  model : Label := .clean
deriving Repr

-- What a review can use from `p`: the inputs of a check, or the record of the work on a goal.
def Program.inputs (P : Program) (p : String) : Option (List (String × Ty)) :=
  match P.rules.find? (·.name = p), P.goals.find? (·.name = p) with
  | some rule, _ => some rule.params
  | none, some _ => some [("exceptions", .num), ("steps", .text)]
  | none, none => none

end mitra
