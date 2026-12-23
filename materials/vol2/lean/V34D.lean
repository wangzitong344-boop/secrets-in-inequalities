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
private lemma cubicAMGM (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    27*x*y*z ≤ (x+y+z)^3 := by
  nlinarith only [mul_nonneg (sq_nonneg (x-y)) hz,
    mul_nonneg (sq_nonneg (x+y-2*z)) (show 0≤4*(x+y)+z by positivity)]

theorem ex315 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a+b+c=3) :
    Real.sqrt 3 ≤ Real.sqrt (a/(1+2*b))+Real.sqrt (b/(1+2*c))+Real.sqrt (c/(1+2*a)) := by
  let x := Real.sqrt (a/(1+2*b))
  let y := Real.sqrt (b/(1+2*c))
  let z := Real.sqrt (c/(1+2*a))
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hx2 : x^2*(1+2*b)=a := (eq_div_iff (by positivity : (1+2*b)≠0)).mp (Real.sq_sqrt (by positivity))
  have hy2 : y^2*(1+2*c)=b := (eq_div_iff (by positivity : (1+2*c)≠0)).mp (Real.sq_sqrt (by positivity))
  have hz2 : z^2*(1+2*a)=c := (eq_div_iff (by positivity : (1+2*a)≠0)).mp (Real.sq_sqrt (by positivity))
  have aux (x y z a b c : ℝ) (hx : x^2*(1+2*b)=a) (hy : y^2*(1+2*c)=b)
      (hz : z^2*(1+2*a)=c) : x^2*(1+2*y^2+4*y^2*z^2) = (1-8*x^2*y^2*z^2)*a := by
    linear_combination hx + 2*x^2*hy + 4*x^2*y^2*hz
  have E : x^2+y^2+z^2+2*(x^2*y^2+y^2*z^2+z^2*x^2)+36*x^2*y^2*z^2=3 := by
    linear_combination aux x y z a b c hx2 hy2 hz2 + aux y z x b c a hy2 hz2 hx2 + aux z x y c a b hz2 hx2 hy2 + (1-8*x^2*y^2*z^2)*h
  apply (Real.sqrt_le_iff).mpr
  change 0 ≤ x+y+z ∧ 3 ≤ (x+y+z)^2
  refine ⟨by positivity,?_⟩
  by_contra! ht
  have p : x*y+y*z+z*x ≤ 1 := by nlinarith only [ht,sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
  have q : 9*x*y*z ≤ x+y+z := by
    nlinarith only [cubicAMGM x y z hx hy hz,mul_le_mul_of_nonneg_left ht.le (show 0≤x+y+z by positivity)]
  nlinarith only [E,ht,mul_le_mul_of_nonneg_left p (show 0≤x*y+y*z+z*x by positivity),mul_le_mul_of_nonneg_left q (show 0≤x*y*z by positivity)]

end V34

#print axioms V34.ex315
