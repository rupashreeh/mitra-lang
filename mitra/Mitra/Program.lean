/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
-/
import Mitra.Expr
namespace mitra

-- A tool T accepts L and returns L
structure Tool where
  name : String
  input : Ty
  output : Ty := .unit
  accepts : Label := .clean
  returns : Label := .both
deriving DecidableEq, Repr

structure Handler where
  name : String
  param : String
  input : Ty
  inputLabel : Label := .clean
  body : Expr
deriving  Repr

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

-- program ::= tool* agent* model accepts L
structure Program where
  tools : List Tool
  agents : List Agent
  model : Label := .clean
deriving Repr

end mitra
