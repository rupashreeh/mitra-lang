### TRANSITIONS ###

A transition is one small move of a running program. These rules are Mitra's operational semantics. 

## Substitution (Step)

e[d/x] means: in e, put the data d where the name x is.

An agent's next move is one of four things:

done d  it has finished, with the answer d
e -> e' evaluates expression e and steps to a new expression e'
e asks q it needs something from outside, and goes on when the answer comes
stuck 5 the expression makes no sense, such as if 5 . The type checker eliminates this

