module
public meta import Lean
public meta section
namespace SquareFive
-- These elaborators supply candidate numerals only. Coverage.lean and
-- Soundness.lean prove all properties of the numerals needed by the search.
def makeSq : Nat := Id.run do
  let mut x := 0
  for i in [:412] do x := x ||| (1 <<< (i*i))
  return x
def makeRev : Nat := Id.run do
  let mut x := 0
  for i in [:368] do x := x ||| (1 <<< (135369-i*i))
  return x
def makeKeys : Nat := Id.run do
  let mut x := 0
  let mut y := 0
  let mut z := 0
  for i in [:261] do
    let m := (makeSq >>> (i*i)) <<< (2*i*i)
    z := z ||| (y &&& m)
    y := y ||| (x &&& m)
    x := x ||| m
  return z &&& ((1 <<< 135369)-1)
elab "squareMask%" : term => return Lean.mkNatLit makeSq
elab "reverseMask%" : term => return Lean.mkNatLit makeRev
elab "keyMask%" : term => return Lean.mkNatLit makeKeys
end SquareFive
