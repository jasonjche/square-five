module
public import Std
meta import SquareFive.Gen
@[expose] public section
namespace SquareFive
-- Bit i of sq marks a square, and rev stores the bits in reverse order
-- around 135369. The search needs only the forward implications.
def sq : Nat := squareMask%
def rev : Nat := reverseMask%
def keys : Nat := keyMask%
end SquareFive
