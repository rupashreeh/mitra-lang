/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- The running team.
import Mitra.Move

namespace mitra

-- One message waiting in a queue.
structure Message where
  handler : String
  data : Data
  sender : Nat
  reason : Label      -- the label of what made the sender send it
deriving Repr

-- One running agent.
structure Running where
  agent : Agent
  expr : Expr                    -- what is left to do
  reason : Label := .clean       -- the label of what made it do this
  queue : List Message := []
  budget : Nat
  parent : Option Nat := none    -- its supervisor. `main` has none
  stopping : Bool := false       -- told to stop: it takes no more messages
  goal : Option Goal := none     -- the goal it promised, with what is left of the plan
  steps : List Action := []      -- the steps it has done for that goal
  exceptions : Nat := 0          -- how many of them the owner had to allow
deriving Repr

-- The whole team. An agent's address is its place in the list.
structure Team where
  agents : List Running
  spent : Nat := 0
  refused : List Action := []    -- the steps that the owner said no to
deriving Repr

-- Start agent `A` on the data `d`. Its handlers can use its input too.
def Agent.start (A : Agent) (d : Data) (reason : Label) (budget : Nat) : Running :=
  { agent := { A with handlers := A.handlers.map fun h =>
      if h.param = A.param then h else { h with body := h.body.fill A.param d } }
    expr := A.body.fill A.param d
    reason, budget }

end mitra
