module
public import SquareFive.Predicates
@[expose] public section
namespace SquareFive
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def slope (f : Int → Int) (i : Int) := f (i+1) - f i

-- Each forward difference is a supporting slope, including at negative integers.
theorem support {f : Int → Int} (hf : ConvexCost f) (a b : Int) :
    slope f a * (b-a) ≤ f b - f a := by
  by_cases h : a ≤ b
  · have aux (n : Nat) : slope f a * (n:Int) ≤ f (a+n) - f a := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hm : slope f a ≤ f (a+n+1) - f (a+n) := (hf a (a+n) (by omega)).2
        rw [Int.natCast_succ, Int.mul_add, Int.mul_one, ← Int.add_assoc]
        omega
    have H := aux (b-a).toNat
    rw [Int.toNat_of_nonneg (by omega), show a+(b-a)=b by omega] at H
    exact H
  · have aux (n : Nat) : slope f a * (-(n:Int)) ≤ f (a-n) - f a := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hm : f (a-n-1+1) - f (a-n-1) ≤ slope f a :=
          (hf (a-n-1) a (by omega)).2
        rw [show a-(n:Int)-1+1=a-n by omega] at hm
        rw [Int.natCast_succ, show -((n:Int)+1) = - (n:Int) - 1 by omega, Int.mul_sub,
          Int.mul_one, show a-((n:Int)+1)=a-n-1 by omega]
        omega
    have H := aux (a-b).toNat
    rw [Int.toNat_of_nonneg (by omega), show -(a-b)=b-a by omega, show a-(a-b)=b by omega] at H
    exact H

-- Summation by parts for the five differences between the two sorted vectors.
theorem weights {p q r s t i j k l m : Int}
    (hp : 0 ≤ p) (hq : p ≤ q) (hr : q ≤ r) (hs : r ≤ s) (ht : s ≤ t)
    (hi : 0 ≤ i+j+k+l+m) (hj : 0 ≤ j+k+l+m) (hk : 0 ≤ k+l+m) (hl : 0 ≤ l+m)
    (hm : 0 ≤ m) : 0 ≤ p*i + q*j + r*k + s*l + t*m := by
  have h₁ := Int.mul_nonneg hp hi
  have h₂ := Int.mul_nonneg (show 0 ≤ q-p by omega) hj
  have h₃ := Int.mul_nonneg (show 0 ≤ r-q by omega) hk
  have h₄ := Int.mul_nonneg (show 0 ≤ s-r by omega) hl
  have h₅ := Int.mul_nonneg (show 0 ≤ t-s by omega) hm
  simp only [Int.sub_mul, Int.mul_add] at h₁ h₂ h₃ h₄ h₅
  omega
end SquareFive
