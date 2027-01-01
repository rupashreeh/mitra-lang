/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- Goals: what an agent promises to do, step by step.
import Mitra.Label

namespace mitra

-- s ::= think | use t | approve use t | spawn A | send h
inductive Action where
  | think
  | use (t : String)
  | approve (t : String)
  | spawn (A : String)
  | send (h : String)
deriving Repr, DecidableEq

def Action.show : Action → String
  | .think => "think" | .use t => s!"use {t}" | .approve t => s!"approve use {t}"
  | .spawn A => s!"spawn {A}" | .send h => s!"send {h}"

-- goal g = "..." { s, s, ... }
structure Goal where
  name : String
  words : String              -- what it is for, in words
  plan : List Action          -- the steps, in order
deriving Repr

end mitra
