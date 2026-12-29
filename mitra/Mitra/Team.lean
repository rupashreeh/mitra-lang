import Mitra.Move

namespace mitra

-- One message waiting in a queue.
structure Message where
  handler : String
  data : Data
  sender : Nat
  reason : Label
deriving Repr

-- One running agent.
structure Running where
  agent : Agent
  expr : Expr                    -- what is left to do
  reason : Label := .clean       -- the label of what made it do this
  queue : List Message := []
  budget : Nat
deriving Repr

-- The whole team. An agent's address is its place in the list.
structure Team where
  agents : List Running
  spent : Nat := 0
deriving Repr

-- Start agent `A` on the data `d`. Its handlers can use its input too.
def Agent.start (A : Agent) (d : Data) (reason : Label) (budget : Nat) : Running :=
  { agent := { A with handlers := A.handlers.map fun h =>
      if h.param = A.param then h else { h with body := h.body.fill A.param d } }
    expr := A.body.fill A.param d
    reason, budget }

end mitra
