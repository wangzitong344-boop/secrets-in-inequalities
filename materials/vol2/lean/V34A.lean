import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace V34
theorem ex311 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*(1-b) ≤ 1/4 ∨ b*(1-c) ≤ 1/4 ∨ c*(1-a) ≤ 1/4 := by
  by_contra! h
  obtain ⟨u,v,w⟩ := h
  have h1 : a < 1 := by nlinarith
  have h2 : b < 1 := by nlinarith
  have h3 : c < 1 := by nlinarith
  have k (x : ℝ) (hx : 0 ≤ x) (hl : x < 1) : 0 ≤ x*(1-x) ∧ x*(1-x) ≤ 1/4 := by
    constructor
    · exact mul_nonneg hx (by linarith)
    · nlinarith [sq_nonneg (2*x-1)]
  have z := mul_le_mul (mul_le_mul (k a ha h1).2 (k b hb h2).2 (k b hb h2).1 (by norm_num))
    (k c hc h3).2 (k c hc h3).1 (by norm_num)
  have y := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right u (show 0 < b*(1-c) by linarith)) (show 0 < c*(1-a) by linarith)
  nlinarith [mul_lt_mul_of_pos_right v (show 0 < c*(1-a) by linarith)]

theorem ex312 (a b c : ℝ) :
    (a+b+c=3 → a*b+b*c+c*a ≤ a+b+c) ∧
    (0<a+b+c → a+b+c=a*b+b*c+c*a → 3 ≤ a+b+c) := by
  have k : 3*(a*b+b*c+c*a) ≤ (a+b+c)^2 := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  constructor
  · intro h; rw [h] at k ⊢; linarith
  · intro h e; rw [← e] at k; nlinarith

theorem ex314 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a*b*c=1) :
    1/(2+a)+1/(2+b)+1/(2+c) ≤ 1 := by
  have p := congrArg Real.log h
  rw [Real.log_one,Real.log_mul (mul_pos ha hb).ne' hc.ne',Real.log_mul ha.ne' hb.ne'] at p
  have q : 3 ≤ a*b+b*c+c*a := by
    have f := Real.log_le_sub_one_of_pos (mul_pos ha hb)
    have g := Real.log_le_sub_one_of_pos (mul_pos hb hc)
    have j := Real.log_le_sub_one_of_pos (mul_pos hc ha)
    rw [Real.log_mul ha.ne' hb.ne'] at f
    rw [Real.log_mul hb.ne' hc.ne'] at g
    rw [Real.log_mul hc.ne' ha.ne'] at j
    linarith
  field_simp
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

theorem ex411 {ι : Type} (s : Finset ι) (a b : ι → ℝ) :
    Real.sqrt ((∑ i ∈ s, a i)^2 + (∑ i ∈ s, b i)^2) ≤
      ∑ i ∈ s, Real.sqrt ((a i)^2+(b i)^2) := by
  classical
  have step (x y z w : ℝ) : Real.sqrt ((x+z)^2+(y+w)^2) ≤
      Real.sqrt (x^2+y^2)+Real.sqrt (z^2+w^2) := by
    have u := Real.sq_sqrt (show 0 ≤ x^2+y^2 by positivity)
    have v := Real.sq_sqrt (show 0 ≤ z^2+w^2 by positivity)
    have aux : x*z+y*w ≤ Real.sqrt (x^2+y^2)*Real.sqrt (z^2+w^2) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, u, v]
      nlinarith [sq_nonneg (x*w-y*z)]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    nlinarith
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi]
    exact (step _ _ _ _).trans (add_le_add le_rfl ih)

theorem ex313 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a^2+b^2+c^2+a*b*c=4) :
    a+b+c ≤ 3 := by
  have hc2 : c ≤ 2 := by nlinarith [mul_nonneg (mul_nonneg ha hb) hc,sq_nonneg a,sq_nonneg b]
  by_contra! hp
  have q : (3-c)^2 < (a+b)^2 := by nlinarith
  have p := mul_lt_mul_of_pos_left q (show 0 < 2+c by linarith)
  nlinarith only [p,h,mul_nonneg (sub_nonneg.mpr hc2) (sq_nonneg (a-b)),mul_nonneg (sq_nonneg (c-1)) (show 0 ≤ c+2 by linarith)]

theorem prac32 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : 1/a+1/b+1/c=3) :
    1/Real.sqrt (a+b)+1/Real.sqrt (b+c)+1/Real.sqrt (c+a) ≤ 3/Real.sqrt 2 := by
  have aux (x y : ℝ) (hx : 0<x) (hy : 0<y) :
      4*(1/Real.sqrt (x+y))^2 ≤ 1/x+1/y := by
    rw [div_pow,Real.sq_sqrt (by positivity)]
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (x-y)]
  have q (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  exact (q _ _ _).trans (by linarith [aux a b ha hb,aux b c hb hc,aux c a hc ha])

theorem ex431counter :
    let x := (33:ℝ)/25
    let y := (1:ℝ)/25
    3*x+y=4 ∧ 3*x^4+y^4-4 < (37/21)*(3*x^3+y^3-4) := by
  norm_num

theorem ex431four (a k : ℝ) (hk : 2*k+13=Real.sqrt 273) :
    0 ≤ 3*a^4+(4-3*a)^4-4-k*(3*a^3+(4-3*a)^3-4) := by
  have h : (2*k+13)^2=273 := by rw [hk, Real.sq_sqrt (by norm_num)]
  have z := mul_nonneg (sq_nonneg (a-1)) (sq_nonneg (7*a-11+k))
  nlinarith only [z,congrArg (fun t : ℝ => (a-1)^2*t) h]

theorem prac413counter :
    let x := (3:ℝ)/2
    let y := (2:ℝ)/3
    1/2<x ∧ 1/2<y ∧ x*y=1 ∧ 1/(1+2*x)+1/(1+2*y)+1/(1+x+y)<1 := by
  norm_num

end V34

#print axioms V34.ex311
#print axioms V34.ex312
#print axioms V34.ex314
#print axioms V34.ex411
#print axioms V34.ex313
#print axioms V34.prac32
#print axioms V34.ex431counter
#print axioms V34.ex431four
#print axioms V34.prac413counter
