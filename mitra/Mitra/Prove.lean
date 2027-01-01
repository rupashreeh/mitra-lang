/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- Writes the Lean proof file of one program.
import Mitra.Proofs

namespace mitra

-- One promise: what it says in words, the same in Lean, and its proof.
def promise (words claim proof : String) : String :=
  s!"-- {words}\nexample (now : Run program budget H T w) {claim} :=\n  {proof}"

-- What holds for the tool `t`.
def Tool.promises (P : Program) (t : Tool) : List String :=
  let name := repr t.name
  let use := s!"(ask : T.wants program i (.use {name} d))"
  let either := s!"(ask : T.wants program i (.use {name} d) ∨ T.wants program i (.approve {name} d))"
  (if t.accepts.untrusted then [] else
    [promise s!"{t.name}: untrusted data gets here only if the owner is asked first."
      s!"{use} : d.label.untrusted = false" "by simpa using no_hijacking accepted now ask rfl"]) ++
  (if t.accepts.secret then [] else
    [promise s!"{t.name}: private data gets here only if the owner is asked first."
      s!"{use} : d.label.secret = false" "by simpa using no_leaking accepted now ask rfl"]) ++
  match t.input with
  | .checked p => if !P.rules.any (·.name = p) then [] else
    [promise s!"{t.name}: every answer that gets here passed the check {p}."
      s!"{either} :\n    ∃ who v, d.val = .checked {repr p} who v ∧ (program.rules.find? (·.name = {repr p})).any (·.passes v)"
      "no_unchecked_answers accepted now ask rfl rfl rfl"]
  | .verified q =>
    [promise s!"{t.name}: every answer that gets here was checked by one agent, and reviewed with {q} by another."
      s!"{either} :\n    ∃ v p who other e, d.val = .verified {repr q} v ∧ who ≠ other ∧ Made H who p v ∧
      (other, .verify {repr q} e) ∈ H ∧ (e.val = .checked p who v ∨ ∃ evidence, e.val = .pair (.checked p who v) evidence)"
      "no_self_certifying accepted now ask rfl rfl"]
  | _ => []

-- The whole proof file of the program in `file`.
def Program.proof (P : Program) (file : String) : String :=
  "\n\n".intercalate <|
    [s!"-- The proof that {file} keeps the promises of Mitra. Written by Mitra, and checked by Lean.\nimport Mitra.Proofs\n\nopen mitra",
      s!"-- The program.\ndef program : Program :=\n{(repr P).pretty}",
      "-- The checker accepts it. Lean runs the checker itself.\ntheorem accepted : program.check = .ok () := rfl"] ++
    P.tools.flatMap (·.promises P) ++
    (if P.model.secret then [] else [promise "The AI never sees private data."
      "(ask : T.wants program i (.think t d n)) : d.label.secret = false"
      "by simpa [program] using no_leaking_to_the_AI accepted now ask"]) ++
    [promise "An agent only uses the tools after its `uses`."
        "(ask : T.wants program i (.use t d) ∨ T.wants program i (.approve t d)) :\n    ∃ A ∈ program.agents, T.names i = some A.name ∧ t ∈ A.uses"
        "no_extra_powers accepted now ask",
      promise "The whole team never spends more than the budget." ": T.spent ≤ budget" "no_overspending accepted now",
      promise "No agent ever gets stuck." "(i : Nat) (there : i < T.agents.length) : T.move program i ≠ .stuck"
        "no_getting_stuck accepted now i there",
      "#print axioms accepted\n"]

end mitra
