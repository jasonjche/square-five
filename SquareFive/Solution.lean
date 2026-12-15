module
public import SquareFive.Comparison
@[expose] public section
namespace SquareFive
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

-- Extend the power to negative arguments by truncating at zero.
private def power (p : Nat) (z : Int) := (max z 0)^p

private theorem positiveDifferences (p : Nat) (i j : Int) (hi : 0 ≤ i) (hij : i ≤ j) :
    0 ≤ (i+1)^p - i^p ∧ (i+1)^p - i^p ≤ (j+1)^p - j^p ∧ i^p ≤ j^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hj : 0 ≤ j := by omega
    have identity (n : Int) : (n+1)^(p+1) - n^(p+1) = ((n+1)^p - n^p) * (n+1) + n^p := by
      rw [Int.pow_succ, Int.pow_succ, Int.sub_mul, Int.mul_add (n^p), Int.mul_one]
      omega
    rw [identity i, identity j]
    have lo := Int.mul_nonneg ih.1 (show 0 ≤ i+1 by omega)
    have cmp := Int.mul_le_mul ih.2.1 (show i+1 ≤ j+1 by omega)
      (by omega) (by omega)
    have nn : 0 ≤ i^p := Int.pow_nonneg hi
    refine ⟨by omega, by omega, ?_⟩
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul ih.2.2 hij hi (Int.pow_nonneg hj)

private theorem powerConvex (p : Nat) : ConvexCost (power p) := by
  intro i j hij
  unfold power
  by_cases hi : 0 ≤ i
  · rw [Int.max_eq_left hi, Int.max_eq_left (show 0 ≤ i+1 by omega),
      Int.max_eq_left (show 0 ≤ j by omega), Int.max_eq_left (show 0 ≤ j+1 by omega)]
    exact ⟨(positiveDifferences p i j hi hij).1, (positiveDifferences p i j hi hij).2.1⟩
  · rw [Int.max_eq_right (show i ≤ 0 by omega), Int.max_eq_right (show i+1 ≤ 0 by omega)]
    have h := positiveDifferences p (max j 0) (max (j+1) 0) (by omega) (by omega)
    omega

private theorem energy_eq (p : Nat) {u v w x y : Int} (h : Admissible u v w x y) :
    cost (fun _ => 0) (power p) u v w x y = energy p u v w x y := by
  have aux {z : Int} (hz : IsSq z) : power p z = z^p := by
    obtain ⟨n,rfl⟩ := hz
    unfold power
    rw [Int.max_eq_left (Int.pow_nonneg (Int.natCast_nonneg n))]
  obtain ⟨_,_,_,_,a,b,c,d,e,f,g,h,i,j⟩ := h
  simp only [cost, energy, aux a, aux b, aux c, aux d, aux e, aux f, aux g, aux h, aux i, aux j,
    Int.zero_add]

private theorem lowPowers : ∀ n : Fin 11,
    energy (n.val+1) (-4878) 4978 6903 12978 31122 < energy (n.val+1) (-5998) 7847 9842 11474 30962 := by
  decide +kernel

private theorem middlePowers : ∀ n : Fin 4,
    energy (n.val+12) (-5998) 7847 9842 11474 30962 < energy (n.val+12) (-4878) 4978 6903 12978 31122 := by
  decide +kernel

-- Once p reaches 16, just the largest edge of A beats the full sum for B.
private theorem largePowers (n : Nat) :
    energy (16+n) (-5998) 7847 9842 11474 30962 < (44100 : Int)^(16+n) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    let q := 16+n
    have step : energy (q+1) (-5998) 7847 9842 11474 30962 ≤ energy q (-5998) 7847 9842 11474 30962 * 44100 := by
      have edge (x : Int) (hx : 0 ≤ x) (h : x ≤ 44100) : x^(q+1) ≤ x^q * 44100 := by
        rw [Int.pow_succ]
        exact Int.mul_le_mul_of_nonneg_left h (Int.pow_nonneg hx)
      have h0 := edge (-5998 + 7847) (by decide) (by decide)
      have h1 := edge (-5998 + 9842) (by decide) (by decide)
      have h2 := edge (-5998 + 11474) (by decide) (by decide)
      have h3 := edge (-5998 + 30962) (by decide) (by decide)
      have h4 := edge (7847 + 9842) (by decide) (by decide)
      have h5 := edge (7847 + 11474) (by decide) (by decide)
      have h6 := edge (7847 + 30962) (by decide) (by decide)
      have h7 := edge (9842 + 11474) (by decide) (by decide)
      have h8 := edge (9842 + 30962) (by decide) (by decide)
      have h9 := edge (11474 + 30962) (by decide) (by decide)
      simp only [energy, Int.add_mul]
      omega
    change _ < (44100:Int)^(q+1)
    rw [Int.pow_succ]
    exact Int.lt_of_le_of_lt step (Int.mul_lt_mul_of_pos_right ih (by decide))

private theorem highPowers (p : Nat) (hp : 12 ≤ p) :
    energy p (-5998) 7847 9842 11474 30962 < energy p (-4878) 4978 6903 12978 31122 := by
  by_cases small : p < 16
  · have h := middlePowers ⟨p-12, by omega⟩
    simpa only [show p-12+12=p by omega] using h
  have h := largePowers (p-16)
  rw [show 16+(p-16)=p by omega] at h
  apply Int.lt_of_lt_of_le h
  unfold energy
  have h0 : (0:Int) ≤ ((-4878:Int) + 4978)^p := Int.pow_nonneg (by decide)
  have h1 : (0:Int) ≤ ((-4878:Int) + 6903)^p := Int.pow_nonneg (by decide)
  have h2 : (0:Int) ≤ ((-4878:Int) + 12978)^p := Int.pow_nonneg (by decide)
  have h3 : (0:Int) ≤ ((-4878:Int) + 31122)^p := Int.pow_nonneg (by decide)
  have h4 : (0:Int) ≤ ((4978:Int) + 6903)^p := Int.pow_nonneg (by decide)
  have h5 : (0:Int) ≤ ((4978:Int) + 12978)^p := Int.pow_nonneg (by decide)
  have h6 : (0:Int) ≤ ((4978:Int) + 31122)^p := Int.pow_nonneg (by decide)
  have h7 : (0:Int) ≤ ((6903:Int) + 12978)^p := Int.pow_nonneg (by decide)
  have h8 : (0:Int) ≤ ((6903:Int) + 31122)^p := Int.pow_nonneg (by decide)
  rw [show (12978:Int)+31122 = 44100 by decide]
  omega

/-- Exactly one switch in the unique energy minimizer as the positive integer
exponent varies. Strict ordering of the inputs fixes a representative of each set. -/
theorem powerSwitch (p : Nat) (hp : 1 ≤ p) (u v w x y : Int)
    (h : Admissible u v w x y) :
    (p ≤ 11 → ¬ (u = -4878 ∧ v = 4978 ∧ w = 6903 ∧ x = 12978 ∧ y = 31122) →
      energy p (-4878) 4978 6903 12978 31122 < energy p u v w x y) ∧
    (12 ≤ p → ¬ (u = -5998 ∧ v = 7847 ∧ w = 9842 ∧ x = 11474 ∧ y = 30962) →
      energy p (-5998) 7847 9842 11474 30962 < energy p u v w x y) := by
  have H := frontier.2.2.2 u v w x y h
  rcases H with ha | hb | other
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ha
    exact ⟨by simp, fun h₁ _ => highPowers p h₁⟩
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hb
    refine ⟨fun h₁ _ => ?_, by simp⟩
    have l := lowPowers ⟨p-1, by omega⟩
    simpa only [show p-1+1=p by omega] using l
  · have ha : ¬ (u = -4878 ∧ v = 4978 ∧ w = 6903 ∧ x = 12978 ∧ y = 31122) := by omega
    have hb : ¬ (u = -5998 ∧ v = 7847 ∧ w = 9842 ∧ x = 11474 ∧ y = 30962) := by omega
    have z : ConvexCost (fun _ => 0) := by intro i j _; simp
    have cmp := convexFrontier _ _ z (powerConvex p) u v w x y h ha hb
    rw [energy_eq p frontier.1, energy_eq p frontier.2.1, energy_eq p frontier.2.2.1,
      energy_eq p h] at cmp
    constructor
    · intro small _
      have l := lowPowers ⟨p-1, by omega⟩
      rw [show (⟨p-1, by omega⟩ : Fin 11).val+1=p by simp; omega] at l
      exact Int.lt_of_lt_of_le l (Int.le_trans (Int.max_le.mp cmp.1).2 cmp.2)
    · intro large _
      exact Int.lt_of_lt_of_le (highPowers p large) (Int.le_trans (Int.max_le.mp cmp.1).1 cmp.2)
end SquareFive
