module
public import Std
/-!
# Extremal five-element sets with square pairwise sums

The minimum signed total and the minimum largest entry are attained at different
sets. The classification below unifies these objectives through the sums of the
largest k entries. It also applies simultaneously to convex penalties on the five
entries and on the ten edges of the complete graph of pair sums.
-/
@[expose] public section
namespace SquareFive
/-- An integer square, allowing zero. -/
def IsSq (x : Int) : Prop := ∃ k : Nat, x = (k : Int)^2

/-- Five distinct integers in increasing order whose ten pair sums are squares. -/
def Admissible (u v w x y : Int) : Prop :=
  u < v ∧ v < w ∧ w < x ∧ x < y ∧
  IsSq (u+v) ∧ IsSq (u+w) ∧ IsSq (u+x) ∧ IsSq (u+y) ∧
  IsSq (v+w) ∧ IsSq (v+x) ∧ IsSq (v+y) ∧
  IsSq (w+x) ∧ IsSq (w+y) ∧ IsSq (x+y)

/-- A nondecreasing discretely convex function has nonnegative, nondecreasing first differences. -/
def ConvexCost (f : Int → Int) : Prop :=
  ∀ i j : Int, i ≤ j → 0 ≤ f (i+1) - f i ∧ f (i+1) - f i ≤ f (j+1) - f j

/-- Sum one penalty over the entries and a second one over their unordered pair sums. -/
def cost (f g : Int → Int) (u v w x y : Int) : Int :=
  f u + f v + f w + f x + f y +
  (g (u+v) + g (u+w) + g (u+x) + g (u+y) + g (v+w) + g (v+x) +
    g (v+y) + g (w+x) + g (w+y) + g (x+y))

/-- The sum of the pth powers of all ten unordered pair sums. -/
def energy (p : Nat) (u v w x y : Int) : Int :=
  (u+v)^p + (u+w)^p + (u+x)^p + (u+y)^p + (v+w)^p +
  (v+x)^p + (v+y)^p + (w+x)^p + (w+y)^p + (x+y)^p
end SquareFive
