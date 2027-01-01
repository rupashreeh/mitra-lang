/-
Copyright (c) 2026 RUPASHREE RANGAIYENGAR. Released under the MIT license, as described in the file LICENSE.
Authors: RUPASHREE RANGAIYENGAR
-/
namespace mitra

structure Label where
   untrusted : Bool
   secret : Bool
deriving Repr, DecidableEq

namespace Label

-- The only four labels there are.
def clean : Label := { untrusted := false, secret := false }
def untrustedOnly : Label := { untrusted := true, secret := false }
def secretOnly : Label := { untrusted := false, secret := true }
def both : Label := { untrusted := true, secret := true }

def join (a b : Label) : Label :=
{
   untrusted := a.untrusted || b.untrusted
   secret := a.secret || b.secret
}

def meet (a b : Label) : Label :=
{
   untrusted := a.untrusted && b.untrusted
   secret := a.secret && b.secret
}

def allowed (a limit : Label) : Bool :=
  (!a.untrusted || limit.untrusted) && (!a.secret || limit.secret)

-- Anything mixed with untrusted data is untrusted.
theorem join_keeps_untrusted (a b : Label) (h : a.untrusted = true) :
    (join a b).untrusted = true := by
  simp [join, h]

-- allowed is an order.
theorem allowed_refl (a : Label) : allowed a a = true := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rfl

theorem allowed_trans (a b c : Label) (h : allowed a b = true) (g : allowed b c = true) :
    allowed a c = true := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;> simp_all [allowed]

theorem allowed_antisymm (a b : Label) (h : allowed a b = true) (g : allowed b a = true) :
    a = b := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;> simp_all [allowed]
end Label

end mitra
