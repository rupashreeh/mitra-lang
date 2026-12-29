### MITRA ###
Mitra is a programming language with an entire runtime framework for AI agents. It was built with the idea that AI agents entire lifecycle needs to be managed from spawning to stopping and their remarkable similarity to actors. I am building Mitra because AI agents have routinely started reading our email, moving our money, building our tax forms, editing our photos and hearing about our health. We should not have to simply hope they behave. I want people to share something as personal as their medical information with confidence, knowing that no one but them can make their agent do something they did not intend. So Mitra makes safety part of the language itself, with promises that are mathematically proved and an audit that any person can read. Mitra means "friend" in Sanskrit, and that is what I want it to be: a language of agents, for agents and by a human

An AI agentic program written in Mitra can only do what its owner (programmer) allowed, even when the AI model is wrong or someone is trying to trick it. 

It comes with seven promises established as proofs in Lean.

1) No hijacking : Untrusted data never triggers a protected action unless you approve that exact action.
2) No leaking: Private data never reaches anyone you haven't allowed unless you approve that exact action.
3) No extra powers: An agent and its helpers only ever use the tools you granted.
4) No overspending: The whole team together never spends more than the budget you set.
5) No getting stuck: Every agent has either finished or has a next step it can take.
6) No unchecked answers: A tool that requires a check never receives an answer that failed it.
7) No self-certifying: An answer only counts as verified after a different agent has checked it against the evidence.

The proofs rely on each tool being labelled correctly.

## Programs

A program is a list of declarations. There are seven kinds of declarations:

- An **agent** has a name, a list of tools it may use, a lifecycle, and the steps it follows.
- A **tool** is something an agent can do, such as reading email or paying a bill. It says which data it accepts and how far its answers can be trusted.
- The **model** line says which data the AI provider may see.
- A **goal** has a name, says what an agent should achieve, and gives the plan it must follow.
- A **check** is a yes or no rule that an answer must pass.
- A **review** is a rule a second agent uses to judge the first agent's answer, or its work on a goal.
- An **audit** lists promises about this program. The compiler rejects the program if any of them is false.

Every program starts with the agent named `main`.

[SYNTAX.md](SYNTAX.md) defines every symbol and the rest of the language, [AUTOMATON.md](AUTOMATON.md) shows how agents run, and [TRANSITIONS.md](TRANSITIONS.md) gives the exact rule for every move. [PROGRAMS.md](PROGRAMS.md) gives sample programs that you can run. 

### Labels

All data has labels.

- **Untrusted** means someone outside could have influenced it, like an email.
- **Private** means only the owner should see it, like a medical note.
- **Clean** means that the data is neither untrusted nor private.

Labels follow the data everywhere , through the AI, through messages, and through if decisions. Anything made from untrusted data is untrusted too.

## Getting started

### Install Mitra

You need a Mac or Linux computer. Windows isn't tested yet.

1. **Install [Lean](https://lean-lang.org)**, which Mitra is built on. Then open a new terminal.

   ```
   curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
   ```

2. **Download the source, unzip it and build it.** The first time also downloads the right version of Lean.

   ```
   unzip mitra-core.zip
   cd mitra-core
   lake build Mitra
   ```

3. **Turn on the `mitra` command**, from inside the `mitra-core` folder. On Linux, use `~/.bashrc` instead of `~/.zshrc`. Then open a new terminal.

   ```
   echo "export PATH=\"$PWD/bin:\$PATH\"" >> ~/.zshrc
   ```

4. **Check that it works**, from inside the `mitra-core` folder. It should print `accepted`.

   ```
   mitra check examples/bill.mitra
   ```

If you move the `mitra-core` folder, repeat step 3 from its new place. To uninstall Mitra, delete the folder and the line that step 3 added.

### Write your first program

1. **Write it.** Save this as `remind.mitra`. It is also in [examples](examples/remind.mitra).

   ```
   tool readNotes() -> Text   returns private
   tool remind(Text)          accepts private

   model accepts private

   agent main() uses readNotes, remind {
     let notes = use readNotes() else stop
     let text = think[Text]("Write a one-line reminder", notes) cap 5 else stop
     approve use remind(text)
   }
   ```

2. **Build it.** This finds mistakes, writes the proof for your program, and has Lean check it.

   ```
   mitra build remind.mitra
   ```

3. **Rehearse it.** The tools and the AI are pretend for now. Save their answers as `remind.json`:

   ```
   {
     "tools": { "readNotes": ["Iron tablet after lunch"] },
     "model": ["Take your iron tablet after lunch."]
   }
   ```

   Then run the program. Mitra asks you before the reminder is sent. Type `yes`, `no` or `stop`.

   ```
   mitra run remind.mitra --world remind.json
   ```

### Acknowledgements ###
I respect great programming and language ideas developed by my esteemed PL colleagues, and I have tried to acknowledge where each idea comes from, to the best of my ability. I utilized Claude to assist in scripting and generating code. All AI-generated code was manually audited, tested and validated by me.
