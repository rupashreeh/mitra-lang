# Transitions

A transition is one small move of a running program. These rules are Mitra's operational semantics.

## Substitution (Step)

`e[d/x]` means: in `e`, put the data `d` where the name `x` is.

```
(use post(x))["hello"/x]   =   use post("hello")
```

If `e` gives `x` a new meaning with `let x` or `some x`, the part after that is left alone.

In Lean this is `fill`, in `Mitra/Step.lean`.

## One move of one agent

An agent's next move is one of four things:

| Move | Meaning |
|---|---|
| `done d` | it has finished, with the answer `d` |
| `e → e'` | it evaluates the expression `e`, and steps to a new expression `e'` |
| `e asks q` | it needs something from outside, and goes on when the answer comes |
| `stuck` | the expression makes no sense, such as `if 5`. The type checker rules this out before the program runs |

`d^L` is data `d` with the label `L`. `→L` is a move that was decided by data with the label `L`. A plain `→` was decided by nothing but the program.

**Going on by itself**

```
let x = d in e                               →    e[d/x]
if true^L then e₁ else e₂                    →L   e₁
if false^L then e₁ else e₂                   →L   e₂
case none^L of none => e₁, some x => e₂      →L   e₁
case (some v)^L of none => e₁, some x => e₂  →L   e₂[v^L/x]
```

**Done**

```
d                      done d
(v^L, w^M)             done (v, w)^(L join M)
first (v, w)^L         done v^L
second (v, w)^L        done w^L
some v^L               done (some v)^L
```

**Asking**

```
think[T] d cap n       asks the AI for a T
use t d                asks the tool t
approve use t d        asks the owner, then the tool t
spawn A d budget n     asks for a new agent A
send h(m) to d         asks to deliver the message m
stop d                 asks to stop the helper d
stop                   gives up its own work
check p d              asks if d passes the check p
verify q d             asks if d passes the review q
commit g               promises the goal g
reflect g              asks for the record of the work on g
self                   asks for its own address
```

When the answer `d` comes back, the expression becomes `d`.

**Inside a `let`**

`let x = e₁ in e₂` first makes the moves of `e₁`, while `e₂` waits:

```
if    e₁ →L e₁'       then   let x = e₁ in e₂  →L     let x = e₁' in e₂
if    e₁ asks q       then   let x = e₁ in e₂  asks q
```

In Lean this is `Expr.move`, in `Mitra/Move.lean`.

## An example

```
let r = use search("news") in case r of none => (), some x => approve use post(x)
```

1. It asks the tool `search`. The answer is `some "Rain tomorrow"`, and it is untrusted.
2. `let` fills in the answer for `r`.
3. `case` finds an answer, so it goes on with `approve use post("Rain tomorrow")`. Untrusted data decided this.
4. It asks the owner. If the owner says yes, the tool `post` is used, and the agent is done.

## The whole team

A team is a list of running agents and what has been spent so far. A running agent has:

```
e        what is left to do
κ        its reason: the label of what made it do this
queue    the messages waiting for it, oldest first
b        its budget
```

Agents run side by side, each on its own thread. Inside one agent, messages are handled one at a time.

The rules describe one move of one agent, and any agent that can move may go next. That is enough to describe agents running at the same time, because they share nothing. While an agent waits for the AI, a tool or the owner, the others go on.

**When the agent moves by itself**

```
e →L e'                  e becomes e', and κ becomes κ join L
e is done, queue empty   it waits
e is done, queue m, ...  it takes m, the oldest, and starts the handler that m names
```

**When it asks.** Everything it hands over, and every answer it gets, has at least the label `κ`.

| It asks for | What happens |
|---|---|
| `self` | it gets its own address |
| `send h(m) to j` | `m` goes to the end of `j`'s queue, with the sender's address and reason |
| `spawn A d budget n`, and `n ≤ b` | a new agent joins with the budget `n`, and `b` becomes `b - n`. The answer is `some` address |
| `think[T] d cap n`, and `n ≤ b` | the AI is asked, `b` becomes `b - n`, and `n` is added to what was spent |
| `spawn` or `think`, and `n > b` | nothing is started or asked, and the answer is `none` |
| `use t d` | the tool is used |
| `approve use t d` | the owner is asked, and the tool is used only after a yes |

An answer from the AI or a tool is `none` if it is missing or has the wrong type.

In Lean this is `Team.move`, in `Mitra/TeamMove.lean`.

## Stopping an agent

`stop a` tells the helper `a` to stop. Only its supervisor, the agent that started it, can do this. If any other agent tries, nothing happens.

1. `a` finishes the message it is working on. It takes no more messages.
2. All helpers of `a` are told to stop too, and their helpers.
3. When `a` has nothing left to do, its unspent budget goes back to its supervisor.

## Giving up

`stop` alone, and `else stop`, end an agent's own work on the current message. Inside Mitra this is `giveUp`.

1. The agent is done with this message, and can take the next one.
2. Its supervisor gets a message for its handler `on failed(a: A) { }`, with the address of the agent. The label of the message is the agent's reason, `κ`.
3. `main` has no supervisor, so the owner is told.

## The owner's emergency stop

The owner can stop the whole team at once. Every agent looks for this before each move, so no agent makes another move after it. What was already sent can't be taken back.

In Lean this is `stopped`, in `Mitra/Run.lean`.

## Checks

| It asks for | What happens |
|---|---|
| `check p(v)`, and `v` passes the rule `p` | the answer is `some (checked p v)` |
| `check p(v)`, and it doesn't | the answer is `none` |

Nobody outside is asked, and nothing is spent.

## Goals

`commit g` makes the agent promise the goal `g`, for the message it is working on. The steps of a plan are `think`, `use t`, `approve use t`, `spawn A` and `send h`. When an agent wants to do a step `s`:

1. If `s` is the next step of its plan, it does `s`. If `s` worked, it is crossed off.
2. If not, and the owner has refused `s` before, the agent gives up.
3. If not, and the agent promised nothing, it does `s`. It also does `s` if its plan is done and `s` is a `send`.
4. Otherwise it pauses, and the owner is asked. After a yes, `s` becomes the next step of its plan, once. After a no, `s` is refused for the whole team, and the agent gives up.

In Lean this is `Team.askOnPlan`, in `Mitra/TeamMove.lean`.

## Reviews

A checked value keeps the address of the agent that checked it. When agent `i` asks for `verify q(a, w)`, and `a` was checked by agent `j`:

| | The answer |
|---|---|
| `i ≠ j`, and `a` and `w` fit the rule of `q` | `some (verified q a)` |
| otherwise | `none` |

So nobody can review an answer they checked themselves. Mitra can't tell where the evidence `w` came from.

## The record of the work on a goal

`reflect g` gives `some` record if the agent promised `g` and its whole plan is done, and `none` otherwise. The record is a checked value, made by Mitra, with the number of steps that the owner had to allow (`exceptions`) and the list of steps (`steps`). `verify` works on it as on any checked value, so nobody can review their own work.
