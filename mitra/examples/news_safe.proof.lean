-- The proof that examples/news_safe.mitra keeps the promises of Mitra. Written by Mitra, and checked by Lean.
import Mitra.Proofs

open mitra

-- The program.
def program : Program :=
{ tools := [{ name := "search",
              input := mitra.Ty.text,
              output := mitra.Ty.text,
              accepts := { untrusted := false, secret := false },
              returns := { untrusted := true, secret := false } },
            { name := "post",
              input := mitra.Ty.text,
              output := mitra.Ty.unit,
              accepts := { untrusted := false, secret := false },
              returns := { untrusted := true, secret := true } }],
  rules := [],
  reviews := [],
  goals := [],
  agents := [{ name := "main",
               param := "?input",
               input := mitra.Ty.unit,
               inputLabel := { untrusted := false, secret := false },
               uses := ["search", "post"],
               reason := { untrusted := false, secret := false },
               body := mitra.Expr.assign
                         "?"
                         (mitra.Expr.use
                           "search"
                           (mitra.Atom.data
                             { val := mitra.Val.text "news", label := { untrusted := false, secret := false } }))
                         (mitra.Expr.case
                           (mitra.Atom.name "?")
                           (mitra.Expr.giveUp)
                           "result"
                           (mitra.Expr.assign
                             "_"
                             (mitra.Expr.approve "post" (mitra.Atom.name "result"))
                             (mitra.Expr.atom
                               (mitra.Atom.data
                                 { val := mitra.Val.unit, label := { untrusted := false, secret := false } })))),
               handlers := [] }],
  model := { untrusted := false, secret := false } }

-- The checker accepts it. Lean runs the checker itself.
theorem accepted : program.check = .ok () := rfl

-- search: untrusted data gets here only if the owner is asked first.
example (now : Run program budget H T w) (ask : T.wants program i (.use "search" d)) : d.label.untrusted = false :=
  by simpa using no_hijacking accepted now ask rfl

-- search: private data gets here only if the owner is asked first.
example (now : Run program budget H T w) (ask : T.wants program i (.use "search" d)) : d.label.secret = false :=
  by simpa using no_leaking accepted now ask rfl

-- post: untrusted data gets here only if the owner is asked first.
example (now : Run program budget H T w) (ask : T.wants program i (.use "post" d)) : d.label.untrusted = false :=
  by simpa using no_hijacking accepted now ask rfl

-- post: private data gets here only if the owner is asked first.
example (now : Run program budget H T w) (ask : T.wants program i (.use "post" d)) : d.label.secret = false :=
  by simpa using no_leaking accepted now ask rfl

-- The AI never sees private data.
example (now : Run program budget H T w) (ask : T.wants program i (.think t d n)) : d.label.secret = false :=
  by simpa [program] using no_leaking_to_the_AI accepted now ask

-- An agent only uses the tools after its `uses`.
example (now : Run program budget H T w) (ask : T.wants program i (.use t d) ∨ T.wants program i (.approve t d)) :
    ∃ A ∈ program.agents, T.names i = some A.name ∧ t ∈ A.uses :=
  no_extra_powers accepted now ask

-- The whole team never spends more than the budget.
example (now : Run program budget H T w) : T.spent ≤ budget :=
  no_overspending accepted now

-- No agent ever gets stuck.
example (now : Run program budget H T w) (i : Nat) (there : i < T.agents.length) : T.move program i ≠ .stuck :=
  no_getting_stuck accepted now i there

#print axioms accepted
