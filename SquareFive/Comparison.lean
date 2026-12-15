module
public import SquareFive.Frontier
public import SquareFive.Convex

@[expose] public section
namespace SquareFive
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

-- At the reference set the weight of a vertex is its own slope plus the
-- slopes of the four incident edges. Adjacent vertices share one edge.
theorem compareCosts {f g : Int → Int} (hf : ConvexCost f) (hg : ConvexCost g)
    {a b c d e u v w x y : Int}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h₁ : e ≤ y) (h₂ : d+e ≤ x+y) (h₃ : c+d+e ≤ w+x+y)
    (h₄ : b+c+d+e ≤ v+w+x+y) (h₅ : a+b+c+d+e ≤ u+v+w+x+y) :
    cost f g a b c d e ≤ cost f g u v w x y := by
  have sf (i j : Int) (h : i ≤ j) : 0 ≤ slope f i ∧ slope f i ≤ slope f j := hf i j h
  have sg (i j : Int) (h : i ≤ j) : 0 ≤ slope g i ∧ slope g i ≤ slope g j := hg i j h
  let pa := (slope f a + slope g (a+b) + slope g (a+c) + slope g (a+d) + slope g (a+e))
  let pb := (slope f b + slope g (a+b) + slope g (b+c) + slope g (b+d) + slope g (b+e))
  let pc := (slope f c + slope g (a+c) + slope g (b+c) + slope g (c+d) + slope g (c+e))
  let pd := (slope f d + slope g (a+d) + slope g (b+d) + slope g (c+d) + slope g (d+e))
  let pe := (slope f e + slope g (a+e) + slope g (b+e) + slope g (c+e) + slope g (d+e))
  have h0 : 0 ≤ pa := by
    unfold pa
    have := (sf a a (by omega)).1
    have hb := (sg (a+b) (a+b) (by omega)).1
    have hc := (sg (a+c) (a+c) (by omega)).1
    have hd := (sg (a+d) (a+d) (by omega)).1
    have he := (sg (a+e) (a+e) (by omega)).1
    omega
  have wa : pa ≤ pb := by
    unfold pa pb
    have := (sf a b (by omega)).2
    have hc := (sg (a+c) (b+c) (by omega)).2
    have hd := (sg (a+d) (b+d) (by omega)).2
    have he := (sg (a+e) (b+e) (by omega)).2
    omega
  have wb : pb ≤ pc := by
    unfold pb pc
    have := (sf b c (by omega)).2
    have ha := (sg (a+b) (a+c) (by omega)).2
    have hd := (sg (b+d) (c+d) (by omega)).2
    have he := (sg (b+e) (c+e) (by omega)).2
    omega
  have wc : pc ≤ pd := by
    unfold pc pd
    have := (sf c d (by omega)).2
    have ha := (sg (a+c) (a+d) (by omega)).2
    have hb := (sg (b+c) (b+d) (by omega)).2
    have he := (sg (c+e) (d+e) (by omega)).2
    omega
  have wd : pd ≤ pe := by
    unfold pd pe
    have := (sf d e (by omega)).2
    have ha := (sg (a+d) (a+e) (by omega)).2
    have hb := (sg (b+d) (b+e) (by omega)).2
    have hc := (sg (c+d) (c+e) (by omega)).2
    omega
  have total := weights (i:=u-a) (j:=v-b) (k:=w-c) (l:=x-d) (m:=y-e)
    h0 wa wb wc wd (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold pa pb pc pd pe at total
  have Fa := support hf a u
  have Fb := support hf b v
  have Fc := support hf c w
  have Fd := support hf d x
  have Fe := support hf e y
  have Gab := support hg (a+b) (u+v)
  have Gac := support hg (a+c) (u+w)
  have Gad := support hg (a+d) (u+x)
  have Gae := support hg (a+e) (u+y)
  have Gbc := support hg (b+c) (v+w)
  have Gbd := support hg (b+d) (v+x)
  have Gbe := support hg (b+e) (v+y)
  have Gcd := support hg (c+d) (w+x)
  have Gce := support hg (c+e) (w+y)
  have Gde := support hg (d+e) (x+y)
  simp only [Int.add_mul, Int.mul_sub, Int.mul_add] at total Gab Gac Gad Gae Gbc Gbd Gbe Gcd Gce Gde Fa Fb Fc Fd Fe
  unfold cost
  omega

/-- Outside the first two solutions, both have cost at most that of the third,
which in turn provides a sharp lower bound for all remaining solutions. -/
theorem convexFrontier (f g : Int → Int) (hf : ConvexCost f) (hg : ConvexCost g)
    (u v w x y : Int) (h : Admissible u v w x y)
    (ha : ¬ (u = -4878 ∧ v = 4978 ∧ w = 6903 ∧ x = 12978 ∧ y = 31122))
    (hb : ¬ (u = -5998 ∧ v = 7847 ∧ w = 9842 ∧ x = 11474 ∧ y = 30962)) :
    max (cost f g (-4878) 4978 6903 12978 31122)
        (cost f g (-5998) 7847 9842 11474 30962) ≤
      cost f g (-2158) 2258 4967 19058 33842 ∧
    cost f g (-2158) 2258 4967 19058 33842 ≤ cost f g u v w x y := by
  constructor
  · apply Int.max_le.mpr
    constructor <;> apply compareCosts hf hg <;> decide
  · have H := frontier.2.2.2 u v w x y h
    rcases H with hA | hB | hC | hD
    · exact (ha hA).elim
    · exact (hb hB).elim
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hC
      exact Int.le_refl _
    · apply compareCosts hf hg <;> omega
end SquareFive
