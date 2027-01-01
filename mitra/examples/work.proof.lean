-- The proof that examples/work.mitra keeps the promises of Mitra. Written by Mitra, and checked by Lean.
import Mitra.Proofs

open mitra

-- The program.
def program : Program :=
{ tools := [{ name := "read",
              input := mitra.Ty.unit,
              output := mitra.Ty.text,
              accepts := { untrusted := false, secret := false },
              returns := { untrusted := false, secret := false } },
            { name := "post",
              input := mitra.Ty.text,
              output := mitra.Ty.unit,
              accepts := { untrusted := false, secret := false },
              returns := { untrusted := true, secret := true } },
            { name := "signOff",
              input := mitra.Ty.verified "followed",
              output := mitra.Ty.unit,
              accepts := { untrusted := false, secret := false },
              returns := { untrusted := true, secret := true } }],
  rules := [],
  reviews := [{ name := "followed",
                rule := "share",
                params := [],
                cond := mitra.Cond.same
                          (mitra.Atom.name "exceptions")
                          (mitra.Atom.data
                            { val := mitra.Val.num 0, label := { untrusted := false, secret := false } }) }],
  goals := [{ name := "share",
              words := "Share today's news",
              plan := [mitra.Action.use "read", mitra.Action.think, mitra.Action.approve "post"] }],
  agents := [{ name := "helper",
               param := "boss",
               input := mitra.Ty.agent "main",
               inputLabel := { untrusted := false, secret := false },
               uses := ["read", "post"],
               reason := { untrusted := false, secret := false },
               body := mitra.Expr.assign
                         "_"
                         (mitra.Expr.commit "share")
                         (mitra.Expr.assign
                           "?"
                           (mitra.Expr.use
                             "read"
                             (mitra.Atom.data
                               { val := mitra.Val.unit, label := { untrusted := false, secret := false } }))
                           (mitra.Expr.case
                             (mitra.Atom.name "?")
                             (mitra.Expr.giveUp)
                             "news"
                             (mitra.Expr.assign
                               "?"
                               (mitra.Expr.think (mitra.Ty.text) (mitra.Atom.name "news") 2)
                               (mitra.Expr.case
                                 (mitra.Atom.name "?")
                                 (mitra.Expr.giveUp)
                                 "short"
                                 (mitra.Expr.assign
                                   "_"
                                   (mitra.Expr.approve "post" (mitra.Atom.name "short"))
                                   (mitra.Expr.assign
                                     "?"
                                     (mitra.Expr.reflect "share")
                                     (mitra.Expr.case
                                       (mitra.Atom.name "?")
                                       (mitra.Expr.giveUp)
                                       "work"
                                       (mitra.Expr.assign
                                         "_"
                                         (mitra.Expr.assign
                                           "?message"
                                           (mitra.Expr.atom (mitra.Atom.name "work"))
                                           (mitra.Expr.send
                                             "done"
                                             (mitra.Atom.name "?message")
                                             (mitra.Atom.name "boss")))
                                         (mitra.Expr.atom
                                           (mitra.Atom.data
                                             { val := mitra.Val.unit,
                                               label := { untrusted := false, secret := false } })))))))))),
               handlers := [] },
             { name := "main",
               param := "?input",
               input := mitra.Ty.unit,
               inputLabel := { untrusted := false, secret := false },
               uses := ["signOff"],
               reason := { untrusted := false, secret := false },
               body := mitra.Expr.assign
                         "?"
                         (mitra.Expr.assign "?0" (mitra.Expr.self) (mitra.Expr.spawn "helper" (mitra.Atom.name "?0") 5))
                         (mitra.Expr.case
                           (mitra.Atom.name "?")
                           (mitra.Expr.giveUp)
                           "h"
                           (mitra.Expr.atom
                             (mitra.Atom.data
                               { val := mitra.Val.unit, label := { untrusted := false, secret := false } }))),
               handlers := [{ name := "done",
                              param := "work",
                              input := mitra.Ty.checked "share",
                              inputLabel := { untrusted := false, secret := false },
                              body := mitra.Expr.assign
                                        "?"
                                        (mitra.Expr.verify "followed" (mitra.Atom.name "work"))
                                        (mitra.Expr.case
                                          (mitra.Atom.name "?")
                                          (mitra.Expr.giveUp)
                                          "sure"
                                          (mitra.Expr.assign
                                            "_"
                                            (mitra.Expr.use "signOff" (mitra.Atom.name "sure"))
                                            (mitra.Expr.atom
                                              (mitra.Atom.data
                                                { val := mitra.Val.unit,
                                                  label := { untrusted := false, secret := false } })))) },
                            { name := "failed helper",
                              param := "h",
                              input := mitra.Ty.agent "helper",
                              inputLabel := { untrusted := false, secret := false },
                              body := mitra.Expr.atom
                                        (mitra.Atom.data
                                          { val := mitra.Val.unit,
                                            label := { untrusted := false, secret := false } }) }] }],
  model := { untrusted := false, secret := false } }

-- The checker accepts it. Lean runs the checker itself.
theorem accepted : program.check = .ok () := rfl

-- read: untrusted data gets here only if the owner is asked first.
example (now : Run program budget H T w) (ask : T.wants program i (.use "read" d)) : d.label.untrusted = false :=
  by simpa using no_hijacking accepted now ask rfl

-- read: private data gets here only if the owner is asked first.
example (now : Run program budget H T w) (ask : T.wants program i (.use "read" d)) : d.label.secret = false :=
  by simpa using no_leaking accepted now ask rfl

-- post: untrusted data gets here only if the owner is asked first.
example (now : Run program budget H T w) (ask : T.wants program i (.use "post" d)) : d.label.untrusted = false :=
  by simpa using no_hijacking accepted now ask rfl

-- post: private data gets here only if the owner is asked first.
example (now : Run program budget H T w) (ask : T.wants program i (.use "post" d)) : d.label.secret = false :=
  by simpa using no_leaking accepted now ask rfl

-- signOff: untrusted data gets here only if the owner is asked first.
example (now : Run program budget H T w) (ask : T.wants program i (.use "signOff" d)) : d.label.untrusted = false :=
  by simpa using no_hijacking accepted now ask rfl

-- signOff: private data gets here only if the owner is asked first.
example (now : Run program budget H T w) (ask : T.wants program i (.use "signOff" d)) : d.label.secret = false :=
  by simpa using no_leaking accepted now ask rfl

-- signOff: every answer that gets here was checked by one agent, and reviewed with followed by another.
example (now : Run program budget H T w) (ask : T.wants program i (.use "signOff" d) ∨ T.wants program i (.approve "signOff" d)) :
    ∃ v p who other e, d.val = .verified "followed" v ∧ who ≠ other ∧ Made H who p v ∧
      (other, .verify "followed" e) ∈ H ∧ (e.val = .checked p who v ∨ ∃ evidence, e.val = .pair (.checked p who v) evidence) :=
  no_self_certifying accepted now ask rfl rfl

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
