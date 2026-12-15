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

/-- The first three solutions in order of total. Every other solution strictly
exceeds the third in the sum of its largest k entries for each k from 1 to 5. -/
theorem frontier :
    Admissible (-4878) 4978 6903 12978 31122 ∧
    Admissible (-5998) 7847 9842 11474 30962 ∧
    Admissible (-2158) 2258 4967 19058 33842 ∧
    ∀ u v w x y : Int, Admissible u v w x y →
      (u = -4878 ∧ v = 4978 ∧ w = 6903 ∧ x = 12978 ∧ y = 31122) ∨
      (u = -5998 ∧ v = 7847 ∧ w = 9842 ∧ x = 11474 ∧ y = 30962) ∨
      (u = -2158 ∧ v = 2258 ∧ w = 4967 ∧ x = 19058 ∧ y = 33842) ∨
      (33842 < y ∧ 52900 < x+y ∧ 57867 < w+x+y ∧ 60125 < v+w+x+y ∧ 57967 < u+v+w+x+y) := by sorry

/-- Outside the first two solutions, both have cost at most that of the third,
which in turn provides a sharp lower bound for all remaining solutions. -/
theorem convexFrontier (f g : Int → Int) (hf : ConvexCost f) (hg : ConvexCost g)
    (u v w x y : Int) (h : Admissible u v w x y)
    (ha : ¬ (u = -4878 ∧ v = 4978 ∧ w = 6903 ∧ x = 12978 ∧ y = 31122))
    (hb : ¬ (u = -5998 ∧ v = 7847 ∧ w = 9842 ∧ x = 11474 ∧ y = 30962)) :
    max (cost f g (-4878) 4978 6903 12978 31122)
        (cost f g (-5998) 7847 9842 11474 30962) ≤
      cost f g (-2158) 2258 4967 19058 33842 ∧
    cost f g (-2158) 2258 4967 19058 33842 ≤ cost f g u v w x y := by sorry

/-- The sum of the pth powers of all ten unordered pair sums. -/
def energy (p : Nat) (u v w x y : Int) : Int :=
  (u+v)^p + (u+w)^p + (u+x)^p + (u+y)^p + (v+w)^p +
  (v+x)^p + (v+y)^p + (w+x)^p + (w+y)^p + (x+y)^p

/-- Exactly one switch in the unique energy minimizer as the positive integer
exponent varies. Strict ordering of the inputs fixes a representative of each set. -/
theorem powerSwitch (p : Nat) (hp : 1 ≤ p) (u v w x y : Int)
    (h : Admissible u v w x y) :
    (p ≤ 11 → ¬ (u = -4878 ∧ v = 4978 ∧ w = 6903 ∧ x = 12978 ∧ y = 31122) →
      energy p (-4878) 4978 6903 12978 31122 < energy p u v w x y) ∧
    (12 ≤ p → ¬ (u = -5998 ∧ v = 7847 ∧ w = 9842 ∧ x = 11474 ∧ y = 30962) →
      energy p (-5998) 7847 9842 11474 30962 < energy p u v w x y) := by sorry
end SquareFive
