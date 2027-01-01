import Mitra.Parser
open mitra

def run (p : Parser α) (source : String) : Except String α := do
  let (a, _) ← p.run { tokens := (← lex 1 source.toList) }
  return a

def greetName : Parser String := do
  expect (.word "on")
  let h ← name
  expect (.sym "(")
  return h

#eval run greetName "on greet(name: Text)"      -- greet
#eval run greetName "on greet name"             -- expected ( but found name
#eval run greetName "on"                        -- the program ends too early
