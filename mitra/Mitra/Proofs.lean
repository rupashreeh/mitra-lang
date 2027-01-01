/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- The seven promises of Mitra, proved for every program that the checker accepts, at every moment of every run.
import Mitra.SafeTeam

namespace mitra

-- `Run P budget H T w` is one moment of a run that started with `budget`: `H` is what the agents asked for so far,
-- `T` is the team, and `w` holds the answers that are still to come. `T.wants P i q`: agent `i` is about to ask `q`.
variable {P : Program} {budget : Nat} {H : History} {T : Team} {w : Nat → Option (Val → Team → Team)}

-- 1. No hijacking. Untrusted data reaches a tool only if the tool accepts it, or the owner is asked first.
theorem no_hijacking (safe : P.check = .ok ()) (now : Run P budget H T w) (ask : T.wants P i (.use t d))
    (tool : P.tools.find? (·.name = t) = some u) : d.label.untrusted = true → u.accepts.untrusted = true := by
  obtain ⟨_, _, _, _, _, u', f, _, _, l⟩ := wants_fine (now.safe (Program.check_ok safe)).1 ask
  rw [tool] at f; cases f
  grind

-- 2. No leaking. Private data reaches a tool only if the tool accepts it, or the owner is asked first.
theorem no_leaking (safe : P.check = .ok ()) (now : Run P budget H T w) (ask : T.wants P i (.use t d))
    (tool : P.tools.find? (·.name = t) = some u) : d.label.secret = true → u.accepts.secret = true := by
  obtain ⟨_, _, _, _, _, u', f, _, _, l⟩ := wants_fine (now.safe (Program.check_ok safe)).1 ask
  rw [tool] at f; cases f
  grind

-- The same for the AI.
theorem no_leaking_to_the_AI (safe : P.check = .ok ()) (now : Run P budget H T w) (ask : T.wants P i (.think t d n)) :
    d.label.secret = true → P.model.secret = true := by
  obtain ⟨_, _, _, _, _, l⟩ := wants_fine (now.safe (Program.check_ok safe)).1 ask
  simp only [Ask.Fine] at l
  grind

-- 3. No extra powers. An agent only uses the tools that its own text says it uses.
theorem no_extra_powers (safe : P.check = .ok ()) (now : Run P budget H T w)
    (ask : T.wants P i (.use t d) ∨ T.wants P i (.approve t d)) :
    ∃ A ∈ P.agents, T.names i = some A.name ∧ t ∈ A.uses := by
  have k := (now.safe (Program.check_ok safe)).1
  rcases ask with ask | ask <;> obtain ⟨_, B, g, m, n, _, _, uses, _⟩ := wants_fine k ask <;>
    exact ⟨B, m, by simp [Team.names, g, n], uses⟩

-- 4. No overspending. The whole team never spends more than the budget.
theorem no_overspending (safe : P.check = .ok ()) (now : Run P budget H T w) : T.spent ≤ budget :=
  Nat.le_trans (Nat.le_add_right _ _) (now.safe (Program.check_ok safe)).2.1

-- 5. No getting stuck. Every agent has a next step, or waits for a message.
theorem no_getting_stuck (safe : P.check = .ok ()) (now : Run P budget H T w) (i : Nat) (there : i < T.agents.length) :
    T.move P i ≠ .stuck := by
  intro s
  have S := Program.check_ok safe
  have := (now.safe S).1.move S (List.getElem?_eq_getElem there)
  rw [s] at this
  exact this

-- 6. No unchecked answers. A tool that takes a `checked p` only gets an answer that passed the check `p`.
theorem no_unchecked_answers (safe : P.check = .ok ()) (now : Run P budget H T w)
    (ask : T.wants P i (.use t d) ∨ T.wants P i (.approve t d))
    (tool : P.tools.find? (·.name = t) = some u) (input : u.input = .checked p) (rule : P.rules.find? (·.name = p) = some r) :
    ∃ who v, d.val = .checked p who v ∧ r.passes v = true := by
  have k := (now.safe (Program.check_ok safe)).1
  have v : Good P H T.names d.val u.input := by
    rcases ask with ask | ask <;> obtain ⟨_, _, _, _, _, u', f, _, v⟩ := wants_fine k ask <;>
      rw [tool] at f <;> cases f
    · exact v.1
    · exact v
  rw [input] at v
  generalize d.val = x at v
  cases v with
  | checked pass _ => exact ⟨_, _, rfl, pass r rule⟩

-- 7. No self-certifying. A tool that takes a `verified q` only gets an answer that one agent, `who`, really checked,
-- and that a different agent, `other`, really reviewed.
theorem no_self_certifying (safe : P.check = .ok ()) (now : Run P budget H T w)
    (ask : T.wants P i (.use t d) ∨ T.wants P i (.approve t d))
    (tool : P.tools.find? (·.name = t) = some u) (input : u.input = .verified q) :
    ∃ v p who other e, d.val = .verified q v ∧ who ≠ other ∧ Made H who p v ∧ (other, .verify q e) ∈ H ∧
      (e.val = .checked p who v ∨ ∃ evidence, e.val = .pair (.checked p who v) evidence) := by
  have k := (now.safe (Program.check_ok safe)).1
  have v : Good P H T.names d.val u.input := by
    rcases ask with ask | ask <;> obtain ⟨_, _, _, _, _, u', f, _, v⟩ := wants_fine k ask <;>
      rw [tool] at f <;> cases f
    · exact v.1
    · exact v
  rw [input] at v
  generalize d.val = x at v
  cases v with
  | verified _ _ _ c ne asked e => cases c with
    | checked _ made => exact ⟨_, _, _, _, _, rfl, ne, made, asked, e.imp id fun e => ⟨_, e⟩⟩

end mitra
