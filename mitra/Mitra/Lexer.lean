/-
Copyright (c) 2026 Rupashree Rangaiyengar. Released under the MIT license, as described in the file LICENSE.
Authors: Rupashree Rangaiyengar
Written with the help of Claude (Anthropic).
-/
namespace mitra

inductive Token where
   | word (s : String)   -- language keywords
   | num (n : Nat)
   | text (s : String)
   | sym (s : String)   -- ( ) { } [ ] , : = ? > < ->
deriving DecidableEq, Repr

partial def lex (line : Nat) : List Char → Except String (List (Token × Nat))
  | [] => .ok []
  | '\n' :: rest => lex (line + 1) rest
  | '-' :: '-' :: rest => lex line (rest.dropWhile (· ≠ '\n'))      -- a comment
  | '-' :: '>' :: rest => add (.sym "->") rest
  | '"' :: rest =>
    match rest.span fun c => c ≠ '"' && c ≠ '\n' with
    | (s, '"' :: rest) => add (.text (String.ofList s)) rest
    | _ => .error s!"line {line}: this text has no closing quote"
  | c :: rest =>
    if c.isWhitespace then lex line rest
    else if c.isDigit then
      let (s, rest) := (c :: rest).span Char.isDigit
      add (.num (String.ofList s).toNat!) rest
    else if c.isAlpha || c = '_' then
      let (s, rest) := (c :: rest).span fun c => c.isAlphanum || c = '_'
      add (.word (String.ofList s)) rest
    else if "(){}[],:=?><".contains c then add (.sym c.toString) rest
    else .error s!"line {line}: Mitra doesn't know the symbol {c}"
where
  add (t : Token) (rest : List Char) : Except String (List (Token × Nat)) := do
    return (t, line) :: (← lex line rest)

end mitra
