## TYPES

Every data in Mitra also has a type. 

T ::= unit | bool | num | text | (T, T) | option T 

## VALUES

A value is the data itself.
 
v ::= () | true | false | n | s | (v, v) | none | some v

A type says what the data is. A label says how careful to be with it. Every piece of data has both. For example, a text from a stranger has the type Text and the label untrusted.

