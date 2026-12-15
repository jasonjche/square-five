module
public import Std
@[expose] public section
namespace SquareFive

def Sq (n : Nat) : Prop := ∃ r : Nat, n = r^2

structure Possible (d z a b c : Nat) : Prop where
  pos : 0 < d
  za : z < a
  ab : a < b
  bc : b < c
  sa : Sq (a^2+d)
  sb : Sq (b^2+d)
  sc : Sq (c^2+d)
  sab : Sq (a^2+b^2+d-z^2)
  sac : Sq (a^2+c^2+d-z^2)
  sbc : Sq (b^2+c^2+d-z^2)

end SquareFive
