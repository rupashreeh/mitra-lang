/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- One move of one agent.
import Mitra.Step

namespace mitra

-- Something an agent asks for. It can't do these by itself.
inductive Ask where
  | think (T : Ty) (question : Data) (cap : Nat)
  | use (t : String) (input : Data)
  | approve (t : String) (input : Data)
  | spawn (A : String) (input : Data) (budget : Nat)
  | send (h : String) (message target : Data)
  | stop (target : Data)
  | giveUp
  | test (p : String) (input : Data)
  | verify (q : String) (input : Data)
  | commit (g : String)
  | reflect (g : String)
  | self
  | offPlan (goal : Goal) (s : Action) (input : Data)   -- ask the owner: may I do `s`? It isn't in my plan
deriving Repr

-- Which step of a plan is this, and with what? `none` if it stays inside the agent.
def Ask.action : Ask → Option (Action × Data)
  | .think _ d _ => some (.think, d)
  | .use t d => some (.use t, d)
  | .approve t d => some (.approve t, d)
  | .spawn A d _ => some (.spawn A, d)
  | .send h m _ => some (.send h, m)
  | _ => none

-- One move of one agent.
inductive Move where
  | done (d : Data)                     -- finished, with the answer d
  | step (why : Label) (e : Expr)       -- go on with e. `why` is the label of the data that decided it
  | ask (q : Ask) (next : Data → Expr)  -- ask for q, then go on with the answer
  | stuck                               -- makes no sense, such as `if 5`

-- Ask for something, and give back the answer.
def Ask.move (q : Ask) : Move := .ask q fun d => .atom (.data d)

def Expr.move : Expr → Move
  | .atom (.data d) => .done d
  | .assign x e₁ e₂ => match e₁.move with
    | .done d => .step .clean (e₂.fill x d)
    | .step why e => .step why (.assign x e e₂)
    | .ask q next => .ask q fun d => .assign x (next d) e₂
    | .stuck => .stuck
  | .ite (.data ⟨.bool b, l⟩) e₁ e₂ => .step l (if b then e₁ else e₂)
  | .case (.data ⟨.none, l⟩) e₁ _ _ => .step l e₁
  | .case (.data ⟨.some v, l⟩) _ x e₂ => .step l (e₂.fill x ⟨v, l⟩)
  | .pair (.data a) (.data b) => .done ⟨.pair a.val b.val, a.label.join b.label⟩
  | .first (.data ⟨.pair v _, l⟩) => .done ⟨v, l⟩
  | .second (.data ⟨.pair _ w, l⟩) => .done ⟨w, l⟩
  | .some (.data ⟨v, l⟩) => .done ⟨.some v, l⟩
  | .think T (.data d) n => (Ask.think T d n).move
  | .use t (.data d) => (Ask.use t d).move
  | .approve t (.data d) => (Ask.approve t d).move
  | .spawn A (.data d) n => (Ask.spawn A d n).move
  | .send h (.data m) (.data a) => (Ask.send h m a).move
  | .stop (.data a) => (Ask.stop a).move
  | .giveUp => Ask.giveUp.move
  | .test p (.data d) => (Ask.test p d).move
  | .verify q (.data d) => (Ask.verify q d).move
  | .commit g => (Ask.commit g).move
  | .reflect g => (Ask.reflect g).move
  | .self => Ask.self.move
  | _ => .stuck

end mitra
