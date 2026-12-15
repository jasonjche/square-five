module
public import SquareFive.Packed
public import SquareFive.Defs
@[expose] public section
namespace SquareFive
set_option autoImplicit false
def target : Nat := 338420
def score (d z a b c : Nat) := 2*(a^2+b^2+c^2)+3*d-z^2

-- Uppercase arguments are squares of the corresponding roots.
def accept (d Z A B C : Nat) : Bool :=
  let v := 2*(A+B+C)+3*d-Z
  if v > target ∨ v % 2 ≠ 0 then true else
  decide (d=9856 ∧ Z=10^2 ∧ A=45^2 ∧ B=90^2 ∧ C=162^2) ||
  decide (d=13845 ∧ Z=43^2 ∧ A=62^2 ∧ B=74^2 ∧ C=158^2) ||
  decide (d=4416 ∧ Z=10^2 ∧ A=53^2 ∧ B=130^2 ∧ C=178^2) ||
  decide (d=1760 ∧ Z=2^2 ∧ A=83^2 ∧ B=106^2 ∧ C=218^2) ||
  decide (d=3003 ∧ Z=13^2 ∧ A=61^2 ∧ B=131^2 ∧ C=211^2) ||
  decide (d=11424 ∧ Z=10^2 ∧ A=74^2 ∧ B=151^2 ∧ C=190^2) ||
  decide (d=16416 ∧ Z=30^2 ∧ A=70^2 ∧ B=147^2 ∧ C=210^2) ||
  decide (d=28704 ∧ Z=2^2 ∧ A=86^2 ∧ B=145^2 ∧ C=250^2)

def low (n : Nat) := (1 <<< n) - 1

-- Traverse the nonempty halves of a 2^w-bit window, starting at off.
def bits : Nat → Nat → Nat → List Nat
  | 0, m, off => if m == 0 then [] else [off]
  | w+1, m, off => if m == 0 then [] else
      let half := 1 <<< w
      bits w (m &&& low half) off ++ bits w (m >>> half) (off+half)

-- At C > B, intersect the tests for C, C+d, A+C+d-Z and B+C+d-Z.
def extensions (d Z A B : Nat) :=
  ((sq >>> (B+d-Z)) &&& (sq >>> (A+d-Z)) &&& (sq >>> d) &&& sq) >>> (B+1)

def checkB (k Z A B : Nat) : Bool :=
  let d := k - A - B
  if 2*k+2*B+d > target+Z then true else
  (bits 18 (extensions d Z A B) (B+1)).all (accept d Z A B)

-- Return a mask of smaller summands in two-square representations of k.
def reps (k : Nat) :=
  (sq &&& (rev >>> (135369-k))) &&& low (k/2+1)

def checkKey (k : Nat) : Bool :=
  let xs := bits 17 (reps k) 0
  xs.all fun Z => xs.all fun A => if Z < A then
    xs.all fun t => if A < t then
      checkB k Z A t && checkB k Z A (k-t)
      else true
    else true

def block (i : Nat) : Bool :=
  (bits 11 ((keys >>> (i*2048)) &&& low 2048) (i*2048)).all checkKey
end SquareFive
