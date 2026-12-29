import Mitra.Program

namespace mitra

-- a[d/x]: in `a`, put the data `d` where the name `x` is.
def Atom.fill (x : String) (d : Data) : Atom → Atom
  | .name y => if y = x then Atom.data d else Atom.name y
  | .data v => .data v

-- e[d/x]: the same for a whole expression.
def Expr.fill (x : String) (d : Data) : Expr → Expr
  | .atom a => .atom (a.fill x d)
  | .assign y e₁ e₂ => .assign y (e₁.fill x d) (if y = x then e₂ else e₂.fill x d)
  | .receive => .receive
  | .ite a e₁ e₂ => .ite (a.fill x d) (e₁.fill x d) (e₂.fill x d)
  | .case a e₁ y e₂ => .case (a.fill x d) (e₁.fill x d) y (if y = x then e₂ else e₂.fill x d)
  | .pair a b => .pair (a.fill x d) (b.fill x d)
  | .first a => .first (a.fill x d)
  | .second a => .second (a.fill x d)
  | .some a => .some (a.fill x d)
  | .spawn A a n => .spawn A (a.fill x d) n
  | .send h a b => .send h (a.fill x d) (b.fill x d)
  | .self => .self
  | .think T a n => .think T (a.fill x d) n
  | .use t a => .use t (a.fill x d)
  | .approve t a => .approve t (a.fill x d)

end mitra
