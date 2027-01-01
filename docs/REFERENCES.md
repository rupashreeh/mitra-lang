# References

> I respect great programming and language ideas, and I have tried to acknowledge where each idea comes from, to the best of my ability.
>
> Rupashree Rangaiyengar

Where Mitra's ideas come from, as honestly as I can say. I direct the design, write the formal language design parts and verify the lean code. All my knowledge has come from graduate courses in programming languages that I have been taking from the last 6 years. Claude, an AI model, wrote the proofs and code and helped with the rules when I got stuck. Claude can't fully trace where its ideas come from. It learned from a very large amount of text and can't list it, so sources may be missing. If you recognise an idea that isn't credited, please add it.

## Ideas that came from me

Managing an agent's whole lifecycle, treating agents as actors, language design, treating semantics as an automaton, building safety into the language with syntax, semantics, types and Lean proofs, agents that examine themselves and are certified by a different agent, goal plans, pausing to ask the owner, message handlers, stopping by the supervisor, plans and proofs a person can read, and giving each program its own proof.

## Looked at while building Mitra

Claude opened these pages or abstracts, and in some cases parts of the paper.

**Language projects seen before the syntax was designed.** Mitra shares ideas with them, so they may have influenced it.

| Source | What Mitra shares with it |
|---|---|
| [Turn](https://github.com/ekizito96/Turn), ekizito96 on GitHub | Agents as actors with `spawn`, `send`, `receive` and mailboxes, typed model answers, waiting for a person |
| [Nudge](https://github.com/NekomyaDev/nudge), NekomyaDev on GitHub | Hard spending limits, declared effects, a trace of each run |
| [BAML](https://github.com/boundaryml/baml), Boundary | Model calls with typed answers |
| [Weft](https://github.com/WeaveMindAI/weft), WeaveMind | Checking before running, pausing for a person |

**Research compared after the main design was set.** The first rule about untrusted data and risky actions was proposed before these were opened. Claude may still have known the older ones, above all CaMeL, from training.

| Source | What it has in common with Mitra |
|---|---|
| Garby, Gordon, Sands. [The LLMbda Calculus: AI Agents, Conversations, and Information Flow](https://arxiv.org/abs/2602.20064), 2026 | The closest work: a calculus for agents with information flow, proved in Lean |
| Debenedetti et al. [Defeating Prompt Injections by Design](https://arxiv.org/abs/2503.18813) (CaMeL), 2025 | Tracking where data came from, checking before a tool runs, and fixing the plan before any untrusted data is read |
| Nikolaou et al. [CaMeLoT](https://arxiv.org/abs/2609.18674), 2026 | Checking a whole plan as a state machine. Close to the goal plans, and seen before their formal design |
| Zhou, D'Antoni, Polikarpova. [Language-Based Agent Control](https://arxiv.org/abs/2605.12863), 2026 | Using types to reject unsafe agent code |
| Bay, Askarov. "Reconciling progress-insensitive noninterference and declassification", CSF 2020, listed on the [Troupe](https://troupe.cs.au.dk/) page | Communicating processes with information flow labels. Only the project page was checked for this list |
| Tallam, Miller. [Operationalizing CaMeL](https://arxiv.org/abs/2505.22852), 2025 | Adding output audits and risk levels to CaMeL. Only a summary was read, for this list |

## Known background

Claude used these well-known ideas from its training. For this list it only confirmed that each work exists, and that its title matches. In a few cases it also opened the first page or abstract.

| Idea in Mitra | Source |
|---|---|
| Actors, mailboxes, no shared state | Hewitt, Bishop, Steiger. [A Universal Modular ACTOR Formalism for Artificial Intelligence](https://ijcai.org/proceedings/1973/31), IJCAI 1973 |
| | Agha. [Actors: A Model of Concurrent Computation in Distributed Systems](https://dspace.mit.edu/handle/1721.1/6952), MIT Press, 1986 |
| Supervisors, `spawn`, `send`, one handler for each message | Armstrong. [Making reliable distributed systems in the presence of software errors](https://erlang.org/pipermail/erlang-questions/2003-November/010649.html), PhD thesis, 2003 (Erlang) |
| Labels that join as data mixes | Denning. [A Lattice Model of Secure Information Flow](https://courses.cs.duke.edu/spring15/cps210/readings/ifc-denning76.pdf), 1976 |
| Checking labels before the program runs, including through `if` | Denning, Denning. [Certification of Programs for Secure Information Flow](https://www.cs.utexas.edu/~shmat/courses/cs380s/denning.pdf), CACM 1977 |
| | Myers. [JFlow: Practical Mostly-Static Information Flow Control](https://www.doi.org/10.1145/292540.292561), POPL 1999 |
| | Sabelfeld, Myers. [Language-Based Information-Flow Security](https://www.cse.chalmers.se/~andrei/jsac.pdf), 2003 |
| The untrusted label | Biba. [Integrity Considerations for Secure Computer Systems](https://apps.dtic.mil/sti/pdfs/ADA039324.pdf), MITRE, 1977 |
| Letting labelled data through on purpose, as `approve` does | Sabelfeld, Sands. [Declassification: Dimensions and Principles](https://www.cse.chalmers.se/~andrei/sabelfeld-sands-jcs07.pdf) |
| Granting tools, never more than your parent has | Dennis, Van Horn. [Programming Semantics for Multiprogrammed Computations](https://cs.ucf.edu/courses/cop6614/fall2005/dennis-vanhorn.pdf), CACM 1966 |
| Least privilege, and needing two parties to agree | Saltzer, Schroeder. [The Protection of Information in Computer Systems](https://web.mit.edu/Saltzer/www/publications/protection/), 1975 |
| A different agent must certify | Clark, Wilson. [A Comparison of Commercial and Military Computer Security Policies](https://www.cs.auckland.ac.nz/compsci725s2c/archive/2007/lectures/handout3/ClarkAComparison.txt), 1987 |
| Checked and verified values, which only Mitra can make | Morris. [Protection in Programming Languages](https://science.slc.edu/jmarshall/courses/2005/fall/cs190/Spapers/9-MorrisProtection.pdf), CACM 1973 |
| Listing the tools an agent uses in its type | Lucassen, Gifford. [Polymorphic Effect Systems](https://research.ibm.com/publications/polymorphic-effect-systems), POPL 1988 |
| "Never stuck", proved step by step | Wright, Felleisen. "A Syntactic Approach to Type Soundness", Information and Computation 115(1), 1994 (checked through [a paper that cites it](https://www.lix.polytechnique.fr/~dale/papers/typesoundness.pdf)) |
| | Pierce. [Types and Programming Languages](https://www.cis.upenn.edu/~bcpierce/tapl/contents.pdf), MIT Press, 2002 |
| Transition rules | Plotkin. [A Structural Approach to Operational Semantics](https://people.csail.mit.edu/feser/pld-s23/plotkin81structural.pdf), 1981 |
| Naming the result of every step with `let` | Flanagan, Sabry, Duba, Felleisen. [The Essence of Compiling with Continuations](https://www.cs.tufts.edu/~nr/cs257/archive/cormac-flanagan/anormal.pdf), PLDI 1993 |
| Stopping a program that leaves its allowed steps | Schneider. [Enforceable Security Policies](https://ecommons.cornell.edu/entities/publication/73f44364-f45e-40b5-b581-301a42619b0d), 2000 |
| A program that comes with a proof anyone can check | Necula. [Proof-Carrying Code](https://courses.grainger.illinois.edu/cs421/fa2010/papers/necula-pcc.pdf), POPL 1997 |
| Emails and web pages that hijack an AI | Greshake et al. [Not what you've signed up for](https://arxiv.org/abs/2302.12173), 2023 |
| Why private data, untrusted text and a way out are dangerous together | Willison. [The lethal trifecta for AI agents](https://simonwillison.net/2025/jun/16/the-lethal-trifecta/), 2025 |
| The proof language | de Moura, Ullrich. [The Lean 4 Theorem Prover and Programming Language](https://lean-lang.org/papers/lean4.pdf), CADE 2021 |

**Related, but not a source that was knowingly used:** Rao, Georgeff. [BDI Agents: From Theory to Practice](https://users.cs.utah.edu/~tch/notes/refs/Rao-Georgeff1995.pdf), 1995. It has agents that commit to goals and plans, so goal plans should be compared with it.
