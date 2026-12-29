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

def clean : Label := { untrusted := false, secret := false }
def untrustedonly : Label := { untrusted := false, secret := false }
def secretonly : Label := { untrusted := false, secret := false }
def both : Label := { untrusted := true, secret := true }


def join (a b : Label) : Label 

end Label



end mitra
