<img src="./mitra.png" alt="Mitra owl logo" width="90" align="right">

# Mitra

Mitra is a programming language for AI agents. It was built with the idea that AI agents' entire lifecycle needs to be managed, from spawning to stopping, and on their remarkable similarity to actors. I am building Mitra because AI agents have routinely started reading our email, moving our money, building our tax forms, editing our photos and hearing about our health. We should not have to simply hope they behave. I want people to share personal information with confidence, knowing that no one but them can make their agent do something they did not intend. So Mitra makes safety part of the language itself, with promises that are mathematically proved and plans that any person can read before they run. Mitra means "friend" in Sanskrit, and that is what I want it to be: a language of agents, for agents and by a human.

An AI agentic program written in Mitra can only do what its owner (programmer) allowed, even when the AI model is wrong or someone is trying to trick it.

It comes with seven promises, established as proofs in Lean:

1. **No hijacking:** Untrusted data never triggers a protected action unless you approve that exact action.
2. **No leaking:** Private data never reaches anyone you haven't allowed unless you approve that exact action.
3. **No extra powers:** An agent and its helpers only ever use the tools you granted.
4. **No overspending:** The whole team together never spends more than the budget you set.
5. **No getting stuck:** Every agent has either finished or has a next step it can take.
6. **No unchecked answers:** A tool that requires a check never receives an answer that failed it.
7. **No self-certifying:** An answer only counts as verified after a different agent has checked it against the evidence.

The proofs rely on each tool being labelled correctly.

## Inspiration
Very little in Mitra is new by itself, and I am grateful to the languages that came before it. Its agents work much like processes in Erlang: they share nothing, they only send each other messages, and each one has a supervisor. That goes back to the actor model of 1973. Its labels for private and untrusted data follow languages like Jif, which checked where information could flow long before there were AI agents. Asking an AI for an answer of a certain type is something BAML does too, and spending limits are also in Nudge. The syntax will look familiar if you know Swift or Rust. What I enjoyed was bringing these ideas together in one small language. The README links to everything I learned from.

## Programs

A program is a list of declarations. There are six kinds of declarations:

- An **agent** has a name, a list of tools it may use, a lifecycle, and the steps it follows.
- A **tool** is something an agent can do, such as reading email or paying a bill. It says which data it accepts and how far its answers can be trusted.
- The **model** line says which data the AI provider may see.
- A **goal** has a name, says what an agent should achieve, and gives the plan it must follow.
- A **check** is a yes or no rule that an answer must pass.
- A **review** is a rule a second agent uses to judge the first agent's answer, or its work on a goal.

Every program starts with the agent named `main`. Mitra checks the whole program before it runs, and refuses to start it if it breaks a rule.

### Labels

All data has labels.

- **Untrusted** means someone outside could have influenced it, like an email.
- **Private** means only the owner should see it, like a medical note.
- **Clean** means that the data is neither untrusted nor private.

Labels follow the data everywhere: through the AI, through messages, and through `if` decisions. Anything made from untrusted data is untrusted too.

### Syntax

`...` means that there can be more of the same. A line that starts with `--` is a comment.

```
declaration
  tool t(T, ...) -> T accepts L returns L
  model accepts L
  check p(x: T, ...) = c
  review q of p(x: T, ...) = c
  goal g = "what it is for" { step, ... }
  agent A(x: T L) uses t, ... when L { s ...  on h(x: T L) { s ... } ... }

T, a type
  Unit   Bool   Number   Text   A   checked p   verified q   (T, T)   T?

L, a label
  clean   untrusted   private   untrusted private

c, a condition
  a > a   a < a   a is a   a contains a   c and c   c or c   not c   (c)

s, a step of an agent
  let x = e
  let x = e else stop          if there is no answer, the agent gives up
  if e { s ... } else { s ... }
  stop                         end my own work
  stop x                       stop my helper x
  e

e, something to do
  think[T](e, ...) cap n       ask the AI, and spend at most n
  use t(e, ...)                use a tool
  approve use t(e, ...)        ask the owner first
  spawn A(e) budget n          start a helper
  send h(e) to x               send a message
  check p(e, ...)              does it pass the check?
  verify q(e, ...)             judge another agent's answer
  commit g                     promise to follow the plan of goal g
  reflect g                    the record of how the work on g went
  x   self   "text"   5   true   false   none   some(e)   first(e)   second(e)

step, a step in the plan of a goal
  think   use t   approve use t   spawn A   send h
```

What you can leave out:

- a tool's `->`, if it gives no answer
- `accepts`, which then means `accepts clean`
- `returns`, which then means `returns untrusted private`
- an agent's input, `uses`, `when` and handlers
- `else { ... }` after an `if`

An agent works through its steps, and then waits for messages. `on h(...)` says what to do with one, and `sender` is whoever sent it. `on failed(x: A)` runs when a helper gives up.

### Examples

| Program | What it shows |
|---|---|
| [letter.mitra](mitra/examples/letter.mitra) | labels, a check and the owner's approval stop a trick in a letter |
| [news_unsafe.mitra](mitra/examples/news_unsafe.mitra) | a program that isn't safe, so Mitra refuses it |
| [news_safe.mitra](mitra/examples/news_safe.mitra) | a news program that Mitra accepts |
| [price.mitra](mitra/examples/price.mitra) | an answer from the AI has to pass a check |
| [review.mitra](mitra/examples/review.mitra) | a second agent verifies the first one's answer |
| [share.mitra](mitra/examples/share.mitra) | an agent commits to the plan of a goal |
| [work.mitra](mitra/examples/work.mitra) | a supervisor reviews the work on a goal |
| [stop.mitra](mitra/examples/stop.mitra) | a supervisor stops its helper |
| [retry.mitra](mitra/examples/retry.mitra) | a helper gives up, and its supervisor starts another |

## Getting started

### Install Mitra

You need a Mac or Linux computer. Windows isn't tested yet.

1. Install [Lean](https://lean-lang.org/), which Mitra is built on. Then open a new terminal.

```
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

2. Download Mitra and build it. The first time also downloads the right version of Lean.

```
git clone https://github.com/rupashreeh/mitra-lang.git
cd mitra-lang/mitra
lake build
```

3. Turn on the `mitra` command, from inside the `mitra-lang/mitra` folder. On Linux, use `~/.bashrc` instead of `~/.zshrc`. Then open a new terminal and go back to the folder.

```
echo "export PATH=\"$PWD/.lake/build/bin:\$PATH\"" >> ~/.zshrc
```

4. Check that it works. It should print its three commands.

```
mitra
```

For now, run `mitra` from inside the `mitra-lang/mitra` folder. To uninstall Mitra, delete the folder and the line that step 3 added.

### The commands

| Command | What it does |
|---|---|
| `mitra run FILE BUDGET` | checks the program, and runs it. The budget is in tokens, and a program that never asks the AI doesn't need one |
| `mitra plan FILE` | lets the AI write the steps, checks them, and saves them for you to read. Nothing runs |
| `mitra prove FILE` | writes the proof that your program keeps its seven promises, for Lean to check |

### Write your first program

1. Write it. This is [examples/remind.mitra](mitra/examples/remind.mitra):

```
-- Writes a one-line reminder from your private notes, and asks you before it is saved.
agent main() uses readFile, writeFile {
  let notes = use readFile("examples/notes.txt") else stop
  let text = think[Text]("Write a one-line reminder. Reply with the reminder only.", notes) cap 1000 else stop
  approve use writeFile("examples/reminder.txt", text)
}

model accepts untrusted private
```

`examples/notes.txt` holds one line: `Iron tablet after lunch`.

2. Run it, with a budget of 1000 tokens. Mitra checks it first, and refuses to start if it isn't safe.

```
mitra run examples/remind.mitra 1000
```

Until you connect an AI, **you** play the AI: type `Take your iron tablet after lunch.` Mitra then asks you before it saves the reminder. Type `yes` or `no`, or `stop!` to stop everything.

3. Prove it. Mitra writes the proof for your program, and Lean checks it.

```
mitra prove examples/remind.mitra
lake env lean examples/remind.proof.lean
```

It should print one line, with the three standard axioms of Lean.

### Connect an AI

Copy the example file. Then open `mitra.config`, and remove the `--` in front of the lines of the AI you have.

```
cp mitra.config.example mitra.config
```

If your AI needs a key, the file holds only the name of a variable, and you set the key itself in the terminal. The file explains how.

### Let the AI write the plan

You can say what you want done, and let the AI write the steps. You still decide which tools it may use. This is [examples/tidy.mitra](mitra/examples/tidy.mitra):

```
-- The AI writes the steps. The programmer says what it may use.
agent main() uses readPublicFile, writeFile {
  plan "Shorten the news in examples/news.txt to five words, and save it in examples/short.txt" cap 15000
}

model accepts untrusted
```

1. Ask for the plan. This needs a connected AI.

```
mitra plan examples/tidy.mitra
```

Mitra checks the steps that the AI wrote. If they break a rule, the AI gets two more tries. A plan that passes is shown to you and saved as `examples/tidy.plan.mitra`. Nothing has run yet.

2. Read the plan. It is an ordinary Mitra program, so you can change it, and you can prove it too.

```
mitra prove examples/tidy.plan.mitra
lake env lean examples/tidy.plan.proof.lean
```

3. Run it when you're happy with it.

```
mitra run examples/tidy.plan.mitra 3000
```

### Connect your calendar, email and web search

These tools don't use AI. Copy the example file:

```
cp tools.config.example tools.config
```

> **Warning:** `tools.config` holds your real passwords and keys. Keep it on your computer. Never share it, paste it in a chat, or put it on GitHub. Mitra refuses to read its secrets into a program or send them to an AI, but anyone who has the file can use them.

Open `tools.config`, remove the `--` in front of the lines of the tool you want, and put your own values where it says `YOUR-...`. The file says where to find each one.

| Tool | What it does | What you need |
|---|---|---|
| `readCalendar()` | reads your Google Calendar, and can't change it | your calendar's secret address |
| `sendEmail(address, message)` | sends one email | a Gmail address and an app password |
| `searchWeb(words)` | gives the first five results | a key for Brave or SerpApi, or your own SearXNG |

`readFile`, `readPublicFile`, `writeFile` and `fetchPage` need no setup.

To try your calendar, run [examples/agenda.mitra](mitra/examples/agenda.mitra). It shows your events, and asks before it emails them. Type `no`, unless you have put your own address in the program and set up email.

```
mitra run examples/agenda.mitra
```

## Where it stands

This is version 1.0, a first version. The seven promises are proved for every program that the checker accepts. The lexer, the parser, the ready tools and the loop that runs the agents are tested, but not proved. Don't use Mitra with real medical records yet.

## Acknowledgements

I respect great programming and language ideas developed by my esteemed PL colleagues, and I have tried to acknowledge where each idea comes from, to the best of my ability, in [REFERENCES.md](docs/REFERENCES.md). I worked with Claude, an AI model made by Anthropic, which wrote much of the Lean code and the proofs. All AI-generated code was manually audited, tested and validated by me.

## License

Mitra is released under the [MIT license](LICENSE).

## Gaps and work to do

This is version 1.0, a first version. Don't trust Mitra with anything important yet.

**What the proofs don't cover**

- The seven promises are proved for every program that the checker accepts, but they rely on each tool being labelled correctly.
- The lexer, the parser, the ready tools, the protection of secrets in `tools.config` and the loop that runs the agents are tested, but not proved.
- Mitra can't tell if an answer is true, only that it passed the checks you wrote. If you approve a harmful action, it happens.
- A review needs evidence of its own, but Mitra can't tell if that evidence really came from somewhere else.

**What hasn't been tried**

- `sendEmail` and `searchWeb` have only been tested with stand-ins, not with real accounts.
- Of the AI connections, only Claude Code has been tried with a real AI. An API key, OpenAI and Ollama have not.
- Mitra has only run small examples, and never on Windows.

**Known limits**

- With Claude Code, `cap` is close but not exact. `spent` counts the whole cap, not what the AI really used.
- An agent has to ask you before it reads a second private file, even if nothing is wrong.
- The checker names the agent and the handler with the mistake, but not the line.
- Nothing limits how many messages can wait for an agent, and a supervisor that always restarts a failing helper never ends.

**Work to do**

- [ ] Try email and web search with real accounts
- [ ] Run `mitra` from any folder
- [ ] Approve an action from a web page or a phone, not only in the terminal
- [ ] An audit: a report in plain language of what a program can and can't do
- [ ] Show the line of every mistake
- [ ] Limit how many messages can wait for an agent
- [ ] Prove more: the parser, and the loop that runs the agents

If you find a gap that isn't here, please open an issue.
