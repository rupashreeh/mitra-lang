/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
-- A first program. In Mitra it would be written:
--
--   tool post(Text)
--
--   agent helper() uses post {
--     on greet(name: Text) {
--       let text = think[Text](name) cap 2 else stop
--       approve use post(text)
--     }
--   }
--
--   agent main() {
--     let a = spawn helper() budget 3 else stop
--     let b = spawn helper() budget 3 else stop
--     send greet("Rupa") to a
--     send greet("Abhay") to b
--   }
import Mitra

namespace mitra

def nothing : Atom := .data ⟨.unit, .clean⟩
def text (s : String) : Atom := .data ⟨.text s, .clean⟩

-- let x = e₁ else stop, and then e₂
def orStop (x : String) (e₁ e₂ : Expr) : Expr :=
  .assign "answer" e₁ (.case (.name "answer") (.atom nothing) x e₂)

def helper : Agent where
  name := "helper"
  param := "start"
  input := .unit
  uses := ["post"]
  body := .atom nothing
  handlers := [{
    name := "greet", param := "name", input := .text
    body := orStop "text" (.think .text (.name "name") 2) (.approve "post" (.name "text")) }]

def main : Agent where
  name := "main"
  param := "start"
  input := .unit
  body :=
    orStop "a" (.spawn "helper" nothing 3) <|
    orStop "b" (.spawn "helper" nothing 3) <|
    .assign "_" (.send "greet" (text "Rupa") (.name "a")) <|
    .send "greet" (text "Abhay") (.name "b")

def demo : Program where
  tools := [{ name := "post", input := .text }]
  agents := [main, helper]

-- A pretend outside. The AI takes one second, and the owner always says yes.
def pretend (i : Nat) : Ask → IO Val
  | .think _ ⟨.text s, _⟩ _ => do
    IO.println s!"agent {i} asks the AI about {s}"
    IO.sleep 1000
    return .some (.text s!"Hello {s}!")
  | .approve t ⟨.text s, _⟩ => do
    IO.println s!"agent {i} asks the owner: may I use {t} with \"{s}\"? yes"
    return .some .unit
  | _ => return .none

end mitra

def main : IO Unit := do
  let start ← IO.monoMsNow
  let team ← mitra.demo.run mitra.pretend 10
  IO.println s!"finished in {(← IO.monoMsNow) - start} ms, spent {team.spent} of 10"
