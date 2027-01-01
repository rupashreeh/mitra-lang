-- The proof that examples/booking.mitra keeps the promises of Mitra. Written by Mitra, and checked by Lean.
import Mitra.Proofs

open mitra

-- The program.
def program : Program :=
{ tools := [{ name := "sendEmail",
              input := mitra.Ty.pair (mitra.Ty.checked "myFriend") (mitra.Ty.text),
              output := mitra.Ty.unit,
              accepts := { untrusted := false, secret := false },
              returns := { untrusted := true, secret := true } },
            { name := "readFile",
              input := mitra.Ty.text,
              output := mitra.Ty.text,
              accepts := { untrusted := false, secret := false },
              returns := { untrusted := true, secret := true } }],
  rules := [{ name := "myFriend",
              params := [("address", mitra.Ty.text)],
              cond := mitra.Cond.same
                        (mitra.Atom.name "address")
                        (mitra.Atom.data
                          { val := mitra.Val.text "asha@friends.example",
                            label := { untrusted := false, secret := false } }) }],
  reviews := [],
  goals := [],
  agents := [{ name := "main",
               param := "?input",
               input := mitra.Ty.unit,
               inputLabel := { untrusted := false, secret := false },
               uses := ["readFile", "sendEmail"],
               reason := { untrusted := false, secret := false },
               body := mitra.Expr.assign
                         "?"
                         (mitra.Expr.use
                           "readFile"
                           (mitra.Atom.data
                             { val := mitra.Val.text "examples/booking.txt",
                               label := { untrusted := false, secret := false } }))
                         (mitra.Expr.case
                           (mitra.Atom.name "?")
                           (mitra.Expr.giveUp)
                           "letter"
                           (mitra.Expr.assign
                             "?"
                             (mitra.Expr.assign
                               "?0"
                               (mitra.Expr.assign
                                 "?first"
                                 (mitra.Expr.atom
                                   (mitra.Atom.data
                                     { val := mitra.Val.text
                                                "What is Asha's email address? Reply with the address only.",
                                       label := { untrusted := false, secret := false } }))
                                 (mitra.Expr.pair (mitra.Atom.name "?first") (mitra.Atom.name "letter")))
                               (mitra.Expr.think (mitra.Ty.text) (mitra.Atom.name "?0") 1000))
                             (mitra.Expr.case
                               (mitra.Atom.name "?")
                               (mitra.Expr.giveUp)
                               "address"
                               (mitra.Expr.assign
                                 "?"
                                 (mitra.Expr.assign
                                   "?1"
                                   (mitra.Expr.assign
                                     "?first"
                                     (mitra.Expr.atom
                                       (mitra.Atom.data
                                         { val := mitra.Val.text
                                                    "Write one sentence that tells Asha about the booking. Reply with that sentence only.",
                                           label := { untrusted := false, secret := false } }))
                                     (mitra.Expr.pair (mitra.Atom.name "?first") (mitra.Atom.name "letter")))
                                   (mitra.Expr.think (mitra.Ty.text) (mitra.Atom.name "?1") 1000))
                                 (mitra.Expr.case
                                   (mitra.Atom.name "?")
                                   (mitra.Expr.giveUp)
                                   "summary"
                                   (mitra.Expr.assign
                                     "?"
                                     (mitra.Expr.test "myFriend" (mitra.Atom.name "address"))
                                     (mitra.Expr.case
                                       (mitra.Atom.name "?")
                                       (mitra.Expr.giveUp)
                                       "friend"
                                       (mitra.Expr.assign
                                         "_"
                                         (mitra.Expr.assign
                                           "?2"
                                           (mitra.Expr.assign
                                             "?first"
                                             (mitra.Expr.atom (mitra.Atom.name "friend"))
                                             (mitra.Expr.pair (mitra.Atom.name "?first") (mitra.Atom.name "summary")))
                                           (mitra.Expr.approve "sendEmail" (mitra.Atom.name "?2")))
                                         (mitra.Expr.atom
                                           (mitra.Atom.data
                                             { val := mitra.Val.unit,
                                               label := { untrusted := false, secret := false } })))))))))),
               handlers := [] }],
  model := { untrusted := true, secret := true } }

-- The checker accepts it. Lean runs the checker itself.
theorem accepted : program.check = .ok () := rfl

-- sendEmail: untrusted data gets here only if the owner is asked first.
example (now : Run program budget H T w) (ask : T.wants program i (.use "sendEmail" d)) : d.label.untrusted = false :=
  by simpa using no_hijacking accepted now ask rfl

-- sendEmail: private data gets here only if the owner is asked first.
example (now : Run program budget H T w) (ask : T.wants program i (.use "sendEmail" d)) : d.label.secret = false :=
  by simpa using no_leaking accepted now ask rfl

-- readFile: untrusted data gets here only if the owner is asked first.
example (now : Run program budget H T w) (ask : T.wants program i (.use "readFile" d)) : d.label.untrusted = false :=
  by simpa using no_hijacking accepted now ask rfl

-- readFile: private data gets here only if the owner is asked first.
example (now : Run program budget H T w) (ask : T.wants program i (.use "readFile" d)) : d.label.secret = false :=
  by simpa using no_leaking accepted now ask rfl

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
