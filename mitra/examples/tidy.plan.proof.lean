-- The proof that examples/tidy.plan.mitra keeps the promises of Mitra. Written by Mitra, and checked by Lean.
import Mitra.Proofs

open mitra

-- The program.
def program : Program :=
{ tools := [{ name := "readPublicFile",
              input := mitra.Ty.text,
              output := mitra.Ty.text,
              accepts := { untrusted := false, secret := false },
              returns := { untrusted := true, secret := false } },
            { name := "writeFile",
              input := mitra.Ty.pair (mitra.Ty.text) (mitra.Ty.text),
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
               uses := ["readPublicFile", "writeFile"],
               reason := { untrusted := false, secret := false },
               body := mitra.Expr.assign
                         "?"
                         (mitra.Expr.use
                           "readPublicFile"
                           (mitra.Atom.data
                             { val := mitra.Val.text "examples/news.txt",
                               label := { untrusted := false, secret := false } }))
                         (mitra.Expr.case
                           (mitra.Atom.name "?")
                           (mitra.Expr.giveUp)
                           "news"
                           (mitra.Expr.assign
                             "?"
                             (mitra.Expr.assign
                               "?0"
                               (mitra.Expr.assign
                                 "?first"
                                 (mitra.Expr.atom
                                   (mitra.Atom.data
                                     { val := mitra.Val.text
                                                "Shorten this news to exactly five words. Reply with only the five words.",
                                       label := { untrusted := false, secret := false } }))
                                 (mitra.Expr.pair (mitra.Atom.name "?first") (mitra.Atom.name "news")))
                               (mitra.Expr.think (mitra.Ty.text) (mitra.Atom.name "?0") 1000))
                             (mitra.Expr.case
                               (mitra.Atom.name "?")
                               (mitra.Expr.giveUp)
                               "short"
                               (mitra.Expr.assign
                                 "_"
                                 (mitra.Expr.assign
                                   "?1"
                                   (mitra.Expr.assign
                                     "?first"
                                     (mitra.Expr.atom
                                       (mitra.Atom.data
                                         { val := mitra.Val.text "examples/short.txt",
                                           label := { untrusted := false, secret := false } }))
                                     (mitra.Expr.pair (mitra.Atom.name "?first") (mitra.Atom.name "short")))
                                   (mitra.Expr.approve "writeFile" (mitra.Atom.name "?1")))
                                 (mitra.Expr.atom
                                   (mitra.Atom.data
                                     { val := mitra.Val.unit, label := { untrusted := false, secret := false } })))))),
               handlers := [] }],
  model := { untrusted := true, secret := false } }

-- The checker accepts it. Lean runs the checker itself.
theorem accepted : program.check = .ok () := rfl

-- readPublicFile: untrusted data gets here only if the owner is asked first.
example (now : Run program budget H T w) (ask : T.wants program i (.use "readPublicFile" d)) : d.label.untrusted = false :=
  by simpa using no_hijacking accepted now ask rfl

-- readPublicFile: private data gets here only if the owner is asked first.
example (now : Run program budget H T w) (ask : T.wants program i (.use "readPublicFile" d)) : d.label.secret = false :=
  by simpa using no_leaking accepted now ask rfl

-- writeFile: untrusted data gets here only if the owner is asked first.
example (now : Run program budget H T w) (ask : T.wants program i (.use "writeFile" d)) : d.label.untrusted = false :=
  by simpa using no_hijacking accepted now ask rfl

-- writeFile: private data gets here only if the owner is asked first.
example (now : Run program budget H T w) (ask : T.wants program i (.use "writeFile" d)) : d.label.secret = false :=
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
