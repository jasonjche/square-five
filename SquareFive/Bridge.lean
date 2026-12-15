module
public import SquareFive.Soundness

@[expose] public section
namespace SquareFive
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

-- Recover the check for an individual key from its interval.
private theorem key_checked
    (blocks : ∀ i : Nat, 0 ≤ i → i < 0+67 → block i = true)
    {k : Nat} (hk : k < 135369) (bit : keys.testBit k = true) :
    checkKey k = true := by
  have eq : k/2048*2048 + k%2048 = k := by omega
  have hb : ((keys >>> (k/2048*2048)) &&& low 2048).testBit (k%2048) = true := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, eq, bit, low_bit (by omega)]
    rfl
  have hm := visited 11 (k/2048*2048) hb (by omega)
  rw [eq] at hm
  exact List.all_eq_true.mp (blocks (k/2048) (by omega) (by omega)) k hm

-- The four shifted square masks retain every possible last square C.
private theorem extension_mem {d Z A B C : Nat}
    (za : Z < A) (ab : A < B) (bc : B < C)
    (sC : Sq C) (sc : Sq (C+d)) (sac : Sq (A+C+d-Z)) (sbc : Sq (B+C+d-Z))
    (small : 2*(A+B+C)+3*d-Z ≤ 338420) :
    C ∈ bits 18 (extensions d Z A B) (B+1) := by
  have eq : B+1+(C-(B+1)) = C := by omega
  have hb : (extensions d Z A B).testBit (C-(B+1)) = true := by
    simp only [extensions, Nat.testBit_shiftRight, Nat.testBit_and, eq,
      show B+d-Z+C=B+C+d-Z by omega, show A+d-Z+C=A+C+d-Z by omega,
      show d+C=C+d by omega, square_bit sC (by omega), square_bit sc (by omega),
      square_bit sac (by omega), square_bit sbc (by omega), Bool.and_true]
  have hm := visited 18 (B+1) hb (by omega)
  rw [eq] at hm
  exact hm

-- Z, A and min B (A+d) are distinct smaller summands in three
-- representations of k. Trying both orientations recovers B.
private theorem select
    (blocks : ∀ i : Nat, 0 ≤ i → i < 0+67 → block i = true)
    {d Z A B C : Nat} (pos : 0 < d) (za : Z < A) (ab : A < B) (bc : B < C)
    (sZ : Sq Z) (sA : Sq A) (sB : Sq B) (sC : Sq C)
    (sa : Sq (A+d)) (sb : Sq (B+d)) (sc : Sq (C+d))
    (sab : Sq (A+B+d-Z)) (sac : Sq (A+C+d-Z)) (sbc : Sq (B+C+d-Z))
    (small : 2*(A+B+C)+3*d-Z ≤ 338420) :
    accept d Z A B C = true := by
  let k := A+B+d
  let t := min B (A+d)
  have hk : k < 135369 := by omega
  have hz : R k Z := ⟨sZ,sab,by omega⟩
  have ha : R k A := ⟨sA,by rw [show k-A = B+d by omega]; exact sb,by omega⟩
  have ht : R k t := by
    by_cases e : B ≤ A+d
    · rw [show t=B by omega]
      exact ⟨sB,by rw [show k-B=A+d by omega]; exact sa,by omega⟩
    · rw [show t=A+d by omega]
      exact ⟨sa,by rw [show k-(A+d)=B by omega]; exact sB,by omega⟩
  have at' : A < t := by omega
  have check := key_checked blocks hk (hasKey hk hz ha ht za at')
  unfold checkKey at check
  have h₁ := List.all_eq_true.mp check Z (rep_member hk hz)
  have h₂ := List.all_eq_true.mp h₁ A (rep_member hk ha)
  simp only [ite_eq_left za] at h₂
  have h₃ := List.all_eq_true.mp h₂ t (rep_member hk ht)
  simp only [ite_eq_left at', Bool.and_eq_true] at h₃
  have test : checkB k Z A B = true := by
    by_cases e : B ≤ A+d
    · simpa only [show t=B by omega] using h₃.1
    · simpa only [show k-t=B by omega] using h₃.2
  have keep : ¬ 2*k+2*B+d > target+Z := by unfold target; omega
  simp only [checkB, show k-A-B=d by omega, ite_eq_right keep] at test
  exact List.all_eq_true.mp test C (extension_mem za ab bc sC sc sac sbc small)

theorem validAux (blocks : ∀ i : Nat, 0 ≤ i → i < 0+67 → block i = true)
    {d z a b c : Nat} (h : Possible d z a b c) (small : score d z a b c ≤ target) :
    accept d (z^2) (a^2) (b^2) (c^2) = true := by
  have two : (2 : Nat) ≠ 0 := by decide
  exact select blocks h.pos (Nat.pow_lt_pow_left h.za two) (Nat.pow_lt_pow_left h.ab two)
    (Nat.pow_lt_pow_left h.bc two) ⟨z,rfl⟩ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩
    h.sa h.sb h.sc h.sab h.sac h.sbc small

end SquareFive
