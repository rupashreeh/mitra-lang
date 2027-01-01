import Mitra.AI

def main : IO Unit := do
  let ai ← mitra.AI.load "mitra.config"
  IO.println (← ai.ask "Say hello in five words." 1000)
