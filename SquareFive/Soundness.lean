module
public import SquareFive.Coverage
@[expose] public section
namespace SquareFive
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem low_bit {i n : Nat} (h : i < n) : (low n).testBit i = true := by
  simp [low, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,h]

-- Splitting a mask into equal halves visits every set bit in its width.
theorem visited {m i : Nat} (w off : Nat) (h : m.testBit i = true) (hi : i < 2^w) :
    off+i ∈ bits w m off := by
  induction w generalizing off m i with
  | zero =>
    have hn : m ≠ 0 := by intro e; rw [e,Nat.zero_testBit] at h; contradiction
    have hz : i=0 := by omega
    simp [bits, hn, hz]
  | succ w ih =>
    have hn : m ≠ 0 := by intro e; rw [e,Nat.zero_testBit] at h; contradiction
    rw [Nat.pow_succ] at hi
    simp only [bits, beq_iff_eq, ite_eq_right hn, List.mem_append]
    by_cases hl : i < 2^w
    · left
      apply ih _ _ hl
      rw [Nat.testBit_and, h, low_bit (by rw [Nat.one_shiftLeft]; exact hl)]
      rfl
    · right
      rw [Nat.one_shiftLeft, show off+i=off+2^w+(i-2^w) by omega]
      apply ih _ _ (by omega)
      rw [Nat.testBit_shiftRight,show 2^w+(i-2^w)=i by omega,h]

theorem covered_at {n i : Nat} (h : covers n = true) (h₁ : i<n) :
    sq.testBit (i*i) = true ∧ (i < 368 → rev.testBit (135369-i*i) = true) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [covers, Bool.and_eq_true, Bool.and_eq_true] at h
    by_cases e : i = n
    · subst n
      refine ⟨h.1.1,fun hh => ?_⟩
      simpa only [ite_eq_left hh] using h.1.2
    · exact ih h.2 (by omega)

theorem square_bit {v : Nat} (s : Sq v) (h : v ≤ 169210) : sq.testBit v = true := by
  obtain ⟨i,rfl⟩ := s
  have hi : i < 412 := by
    apply Classical.byContradiction
    intro bad
    have := Nat.pow_le_pow_left (show 412 ≤ i by omega) 2
    omega
  rw [Nat.pow_two]
  exact (covered_at covered hi).1

theorem reverse_bit {v : Nat} (s : Sq v) (h : v < 135369) :
    rev.testBit (135369-v) = true := by
  obtain ⟨i,rfl⟩ := s
  have hi : i < 368 := by
    apply Classical.byContradiction
    intro bad
    have := Nat.pow_le_pow_left (show 368 ≤ i by omega) 2
    omega
  rw [Nat.pow_two]
  exact (covered_at covered (show i<412 by omega)).2 hi

-- R k t says t is the smaller square in a representation of k.
def R (k t : Nat) : Prop := Sq t ∧ Sq (k-t) ∧ 2*t ≤ k

theorem rep_member {k t : Nat} (hk : k < 135369) (hr : R k t) :
    t ∈ bits 17 (reps k) 0 := by
  obtain ⟨s,r,h⟩ := hr
  have hs : (reps k).testBit t = true := by
    rw [reps, Nat.testBit_and, Nat.testBit_and,Nat.testBit_shiftRight]
    rw [square_bit s (by omega), low_bit (by omega),
      show 135369-k+t=135369-(k-t) by omega,reverse_bit r (by omega)]
    rfl
  simpa using visited 17 0 hs (by omega)

theorem hasRow {k t : Nat} (hk : k < 135369) (hr : R k t) :
    ∃ i, i < 261 ∧ t=i*i ∧ (row i).testBit k = true := by
  obtain ⟨⟨i,rfl⟩,s,h⟩ := hr
  have hi : i < 261 := by
    apply Classical.byContradiction
    intro bad
    have := Nat.pow_le_pow_left (show 261 ≤ i by omega) 2
    omega
  rw [Nat.pow_two] at *
  refine ⟨i,hi,rfl,?_⟩
  rw [row, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      show i*i+(k-2*i*i) = k-i*i by rw [Nat.mul_assoc];omega,
      square_bit s (by omega)]
  simp only [Bool.and_true,decide_eq_true_eq,Nat.mul_assoc]
  omega

theorem hasKey {k z a t : Nat} (hk : k < 135369)
    (hz : R k z) (ha : R k a) (ht : R k t) (hza : z < a) (hat : a < t) :
    keys.testBit k = true := by
  obtain ⟨i,hi,ei,ri⟩ := hasRow hk hz
  obtain ⟨j,hj,ej,rj⟩ := hasRow hk ha
  obtain ⟨l,hl,el,rl⟩ := hasRow hk ht
  have hij : i < j := by
    apply Classical.byContradiction
    intro bad
    have := Nat.mul_le_mul (show j ≤ i by omega) (show j ≤ i by omega)
    omega
  have hjl : j < l := by
    apply Classical.byContradiction
    intro bad
    have := Nat.mul_le_mul (show l ≤ j by omega) (show l ≤ j by omega)
    omega
  have one (n : Nat) (u : i < n) : (masks n).1.testBit k = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [masks,Nat.testBit_or,Bool.or_eq_true]
      by_cases e : n=i
      · exact Or.inr (e.symm ▸ ri)
      · exact Or.inl (ih (by omega))
  have two (n : Nat) (u : j < n) : (masks n).2.1.testBit k = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [masks,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
      by_cases e : n=j
      · subst n; exact Or.inr ⟨one _ hij,rj⟩
      · exact Or.inl (ih (by omega))
  have three (n : Nat) (u : l < n) : (masks n).2.2.testBit k = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [masks,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
      by_cases e : n=l
      · subst n; exact Or.inr ⟨two _ hjl,rl⟩
      · exact Or.inl (ih (by omega))
  rw [← tally,Nat.testBit_and,three _ hl,low_bit hk]
  rfl
end SquareFive
