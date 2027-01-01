/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude.
-/
-- The parser: turns the words into a program.
import Mitra.Program
import Mitra.Lexer

namespace mitra

structure ParserState where
  tokens : List (Token × Nat)
  line : Nat := 1
  fresh : Nat := 0            -- for making new names

abbrev Parser := StateT ParserState (Except String)

def fail (message : String) : Parser α := do
  throw s!"line {(← get).line}: {message}"

def Token.show : Token → String
  | .word s | .sym s => s
  | .num n => toString n
  | .text s => s!"\"{s}\""

-- Look at the next token without taking it.
def peek : Parser (Option Token) := do
  return (← get).tokens.head?.map (·.1)

def next : Parser Token := do
  match (← get).tokens with
  | [] => fail "the program ends too early"
  | (t, line) :: rest =>
    modify fun s => { s with tokens := rest, line }
    return t

-- Take the next token if it is `t`.
def skip (t : Token) : Parser Bool := do
  if (← peek) == some t then _ ← next; return true else return false

def expect (t : Token) : Parser Unit := do
  let found ← next
  unless found == t do fail s!"expected {t.show} but found {found.show}"

def name : Parser String := do
  match ← next with
  | .word s => return s
  | t => fail s!"expected a name but found {t.show}"

def number : Parser Nat := do
  match ← next with
  | .num n => return n
  | t => fail s!"expected a number but found {t.show}"

-- T ::= Unit | Bool | Number | Text | A | (T, T) | T?
partial def type : Parser Ty := do
  let t ← match ← next with
    | .word "Unit" => pure .unit
    | .word "Bool" => pure .bool
    | .word "Number" => pure .num
    | .word "Text" => pure .text
    | .word A => pure (.agent A)
    | .sym "(" => do
      let a ← type
      expect (.sym ",")
      let b ← type
      expect (.sym ")")
      pure (.pair a b)
    | t => fail s!"expected a type but found {t.show}"
  if ← skip (.sym "?") then return .option t else return t

-- L ::= clean | untrusted | private | untrusted private
partial def label (default : Label) : Parser Label := do
  if ← skip (.word "clean") then return .clean
  let untrusted ← skip (.word "untrusted")
  let secret ← skip (.word "private")
  if untrusted || secret then return { untrusted, secret } else return default

def nothing : Expr := .atom (.data ⟨.unit, .clean⟩)

-- Use the answer of `e` as an atom. If it isn't one yet, give it a new name first.
def withAtom (e : Expr) (f : Atom → Expr) : Parser Expr := do
  match e with
  | .atom a => return f a
  | _ =>
    let x := s!"?{(← get).fresh}"
    modify fun s => { s with fresh := s.fresh + 1 }
    return .assign x e (f (.name x))

mutual

-- `names` are the names that mean something here.
partial def expr (names : List String) : Parser Expr := do
  let data (v : Val) : Expr := .atom (.data ⟨v, .clean⟩)
  match ← next with
  | .text s => return data (.text s)
  | .num n => return data (.num n)
  | .sym "(" => inputs names
  | .word "true" => return data (.bool true)
  | .word "false" => return data (.bool false)
  | .word "none" => return data .none
  | .word "self" => return .self
  | .word "first" => call .first
  | .word "second" => call .second
  | .word "some" => call .some
  | .word "use" => let t ← name; call (.use t)
  | .word "approve" => expect (.word "use"); let t ← name; call (.approve t)
  | .word "think" =>
    expect (.sym "["); let t ← type; expect (.sym "]"); expect (.sym "(")
    let a ← inputs names
    expect (.word "cap"); let n ← number
    withAtom a fun a => .think t a n
  | .word "spawn" =>
    let A ← name; expect (.sym "(")
    let a ← inputs names
    expect (.word "budget"); let n ← number
    withAtom a fun a => .spawn A a n
  | .word "send" =>
    let h ← name; expect (.sym "(")
    let m ← inputs names
    expect (.word "to"); let target ← expr names
    let e ← withAtom target fun target => .send h (.name "?message") target
    return .assign "?message" m e
  | .word x => if names.contains x then return .atom (.name x) else fail s!"nothing is named {x} here"
  | t => fail s!"expected something to do but found {t.show}"
where
  call (f : Atom → Expr) : Parser Expr := do
    expect (.sym "(")
    withAtom (← inputs names) f

-- What is between ( and ). Two or more become a pair.
partial def inputs (names : List String) : Parser Expr := do
  if ← skip (.sym ")") then return nothing
  let a ← expr names
  if ← skip (.sym ",") then
    let b ← inputs names
    let b' ← withAtom b fun b => .pair (.name "?first") b
    return .assign "?first" a b'
  else expect (.sym ")"); return a

end

-- The steps up to `}` or the first handler. The result says what to do, given what comes after it.
partial def steps (names : List String) : Parser (Expr → Expr) := do
  match ← peek with
  | none | some (.sym "}") | some (.word "on") => return id
  | some (.word "stop") => do
    _ ← next
    _ ← steps names
    return fun _ => nothing
  | some (.word "let") => do
    _ ← next
    let x ← name
    if names.contains x then fail s!"{x} already has a value here. Choose another name"
    expect (.sym "=")
    let e ← expr names
    let orStop ← skip (.word "else")
    if orStop then expect (.word "stop")
    let rest ← steps (x :: names)
    if orStop then return fun after => .assign "?" e (.case (.name "?") nothing x (rest after))
    else return fun after => .assign x e (rest after)
  | some (.word "if") => do
    _ ← next
    let c ← expr names
    let yes ← block names
    let no ← if ← skip (.word "else") then block names else pure id
    let rest ← steps names
    return fun after => .assign "?" c (.ite (.name "?") (yes (rest after)) (no (rest after)))
  | _ => do
    let e ← expr names
    let rest ← steps names
    return fun after => .assign "_" e (rest after)
where
  block (names : List String) : Parser (Expr → Expr) := do
    expect (.sym "{")
    let e ← steps names
    expect (.sym "}")
    return e

-- ( ) or (x: T L)
def input : Parser (String × Ty × Label) := do
  expect (.sym "(")
  if ← skip (.sym ")") then return ("?input", .unit, .clean)
  let x ← name
  expect (.sym ":")
  let t ← type
  let l ← label .clean
  expect (.sym ")")
  return (x, t, l)

-- on h(x: T L) { steps }
partial def handlers (names : List String) : Parser (List Handler) := do
  unless ← skip (.word "on") do return []
  let h ← name
  let (x, t, l) ← input
  expect (.sym "{")
  let body ← steps (x :: "sender" :: names)
  expect (.sym "}")
  return { name := h, param := x, input := t, inputLabel := l, body := body nothing } :: (← handlers names)

partial def namesList : Parser (List String) := do
  let x ← name
  if ← skip (.sym ",") then return x :: (← namesList) else return [x]

-- agent A(x: T L) uses t, ... when L { steps handlers }
def agent : Parser Agent := do
  let A ← name
  let (x, t, l) ← input
  let uses ← if ← skip (.word "uses") then namesList else pure []
  let reason ← if ← skip (.word "when") then label .clean else pure .clean
  expect (.sym "{")
  let body ← steps [x]
  let hs ← handlers [x]
  expect (.sym "}")
  return { name := A, param := x, input := t, inputLabel := l, uses, reason, body := body nothing, handlers := hs }

-- The types between ( and ). Two or more become a pair.
partial def types : Parser Ty := do
  let a ← type
  if ← skip (.sym ",") then return .pair a (← types)
  expect (.sym ")")
  return a

-- tool t(T, ...) -> T accepts L returns L
def tool : Parser Tool := do
  let t ← name
  expect (.sym "(")
  let input ← if ← skip (.sym ")") then pure .unit else types
  let output ← if ← skip (.sym "->") then type else pure .unit
  let accepts ← if ← skip (.word "accepts") then label .clean else pure .clean
  let returns ← if ← skip (.word "returns") then label .clean else pure .both
  return { name := t, input, output, accepts, returns }

partial def program (P : Program) : Parser Program := do
  if (← peek).isNone then return P
  match ← next with
  | .word "tool" => let t ← tool; program { P with tools := P.tools ++ [t] }
  | .word "agent" => let A ← agent; program { P with agents := P.agents ++ [A] }
  | .word "model" => expect (.word "accepts"); let l ← label .clean; program { P with model := l }
  | t => fail s!"expected tool, agent or model but found {t.show}"

def parse (source : String) : Except String Program := do
  let tokens ← lex 1 source.toList
  let (P, _) ← (program { tools := [], agents := [] }).run { tokens }
  return P

end mitra
