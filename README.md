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

## Syntax ##

x is a variable, A an agent, t a tool, p a check, q a review, n a number, s a text, and * means zero or more.

A program is a list of declarations. There are six kinds of declarations :

Each data has an associated label. 



