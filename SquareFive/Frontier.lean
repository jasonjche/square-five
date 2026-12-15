module
public import SquareFive.Predicates
public import SquareFive.Bridge
public import SquareFive.Blocks
@[expose] public section
namespace SquareFive
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

theorem pair_reduce {u v w x y : Int} (h : Admissible u v w x y) :
    ∃ d z a b c : Nat, Possible d z a b c ∧
      (d : Int) = v-u ∧ u+v=(z:Int)^2 ∧ u+w=(a:Int)^2 ∧
      u+x=(b:Int)^2 ∧ u+y=(c:Int)^2 ∧
      (score d z a b c : Int) = 2*(u+v+w+x+y) := by
  rcases h with ⟨hu,hv,hw,hx,⟨z,hz⟩,⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,
    ⟨ra,hra⟩,⟨rb,hrb⟩,⟨rc,hrc⟩,⟨rab,hab⟩,⟨rac,hac⟩,⟨rbc,hbc⟩⟩
  let d := (v-u).toNat
  have hd : (d : Int) = v-u := Int.toNat_of_nonneg (by omega)
  refine ⟨d,z,a,b,c,?_,hd,hz,ha,hb,hc,?_⟩
  · simp only [← Int.natCast_pow] at hz ha hb hc hra hrb hrc hab hac hbc
    have less {p q : Nat} (hp : p^2 < q^2) : p < q := by
      apply Classical.byContradiction
      intro bad
      have := Nat.pow_le_pow_left (show q ≤ p by omega) 2
      omega
    exact ⟨by omega,less (by omega),less (by omega),less (by omega),
      ⟨ra,by omega⟩,⟨rb,by omega⟩,⟨rc,by omega⟩,
      ⟨rab,by omega⟩,⟨rac,by omega⟩,⟨rbc,by omega⟩⟩
  · simp only [← Int.natCast_pow] at hz ha hb hc
    unfold score
    omega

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
      (33842 < y ∧ 52900 < x+y ∧ 57867 < w+x+y ∧ 60125 < v+w+x+y ∧ 57967 < u+v+w+x+y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide,
    ⟨10, by decide⟩, ⟨45, by decide⟩, ⟨90, by decide⟩, ⟨162, by decide⟩, ⟨109, by decide⟩, ⟨134, by decide⟩, ⟨190, by decide⟩, ⟨141, by decide⟩, ⟨195, by decide⟩, ⟨210, by decide⟩⟩
  · exact ⟨by decide, by decide, by decide, by decide,
    ⟨43, by decide⟩, ⟨62, by decide⟩, ⟨74, by decide⟩, ⟨158, by decide⟩, ⟨133, by decide⟩, ⟨139, by decide⟩, ⟨197, by decide⟩, ⟨146, by decide⟩, ⟨202, by decide⟩, ⟨206, by decide⟩⟩
  · exact ⟨by decide, by decide, by decide, by decide,
    ⟨10, by decide⟩, ⟨53, by decide⟩, ⟨130, by decide⟩, ⟨178, by decide⟩, ⟨85, by decide⟩, ⟨146, by decide⟩, ⟨190, by decide⟩, ⟨155, by decide⟩, ⟨197, by decide⟩, ⟨230, by decide⟩⟩
  intro u v w x y h
  have hu := h.1
  have hv := h.2.1
  have hw := h.2.2.1
  have hx := h.2.2.2.1
  by_cases cut : u+v+w+x+y ≤ 169210
  · obtain ⟨d,z,a,b,c,hp,hd,hz,ha,hb,hc,he⟩ := pair_reduce h
    have ht : score d z a b c ≤ target := by unfold target; omega
    have hs := validAux allBlocks hp ht
    have keep : ¬ (score d z a b c > target ∨ score d z a b c % 2 ≠ 0) := by omega
    unfold score at keep
    have inj (i j : Nat) : i^2 = j^2 ↔ i = j := Nat.pow_left_inj (by decide : (2:Nat) ≠ 0)
    simp only [accept, ite_eq_right keep, Bool.or_eq_true, decide_eq_true_eq, inj, or_assoc] at hs
    rcases hs with h | h | h | h | h | h | h | h
    all_goals
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
      norm_cast at hd hz ha hb hc
      omega
  · right; right; right; omega
end SquareFive
