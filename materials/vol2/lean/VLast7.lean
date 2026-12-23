import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
namespace VLast7

theorem ex523 (a b c k : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (habc : a*b*c=1) (hk : 1<k) :
    1/(a+b^k+c^k)+1/(b+c^k+a^k)+1/(c+a^k+b^k) ≤ 1 := by
  let t := (k-1)/3
  have ht : 0 < t := by dsimp [t]; linarith
  have htp : a^t*b^t*c^t = 1 := by
    rw [← Real.mul_rpow ha.le hb.le,← Real.mul_rpow (mul_pos ha hb).le hc.le,habc,Real.one_rpow]
  have key (x y r : ℝ) (hx : 0<x) (hy : 0<y) (hr : 0≤r) :
      0 ≤ (x^t-y^t)*(x^r-y^r) := by
    rcases le_total y x with h|h
    · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy.le h ht.le))
        (sub_nonneg.mpr (Real.rpow_le_rpow hy.le h hr))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hx.le h ht.le))
        (sub_nonpos.mpr (Real.rpow_le_rpow hx.le h hr))
  have key1 (x y : ℝ) (hx : 0<x) (hy : 0<y) : 0 ≤ (x^t-y^t)*(x-y) := by
    simpa using key x y 1 hx hy zero_le_one
  have aux (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) (hp : x^t*y^t*z^t=1) :
      1/(x+y^k+z^k) ≤ x^t/(x*x^t+y*y^t+z*z^t) := by
    have h := key y z (1+t+t) hy hz (by positivity)
    rw [Real.rpow_add hy, Real.rpow_add hy, Real.rpow_add hz, Real.rpow_add hz,
      Real.rpow_one,Real.rpow_one] at h
    have he (w : ℝ) (hw : 0<w) : w^k=w*w^t*w^t*w^t := by
      rw [show k=1+t+t+t by dsimp [t]; ring,Real.rpow_add hw,Real.rpow_add hw,
        Real.rpow_add hw,Real.rpow_one]
    rw [div_le_div_iff₀ (by positivity) (by positivity),he y hy,he z hz]
    linarith only [mul_nonneg (Real.rpow_nonneg hx.le t) h,
      congrArg (fun u : ℝ => (y*y^t+z*z^t)*u) hp]
  let S := a*a^t+b*b^t+c*c^t
  have hs : 0 < S := by dsimp [S]; positivity
  have hg : 3 ≤ a+b+c := by
    have h := Real.log_le_sub_one_of_pos ha
    have h1 := Real.log_le_sub_one_of_pos hb
    have h2 := Real.log_le_sub_one_of_pos hc
    have hh : Real.log a + Real.log b + Real.log c = 0 := by
      rw [← Real.log_mul ha.ne' hb.ne', ← Real.log_mul (mul_pos ha hb).ne' hc.ne',habc, Real.log_one]
    linarith only [h,h1,h2,hh]
  have hu : a^t+b^t+c^t ≤ S := by
    dsimp [S]
    linarith only [key1 a b ha hb,key1 b c hb hc,key1 c a hc ha,
      mul_le_mul_of_nonneg_right hg (show 0 ≤ a^t+b^t+c^t by positivity)]
  have h1 := aux a b c ha hb hc htp
  have h2 := aux b c a hb hc ha (by rw [← htp]; ring)
  have h3 := aux c a b hc ha hb (by rw [← htp]; ring)
  rw [show b*b^t+c*c^t+a*a^t=S by dsimp [S];ring] at h2
  rw [show c*c^t+a*a^t+b*b^t=S by dsimp [S];ring] at h3
  change _ ≤ a^t/S at h1
  apply (add_le_add (add_le_add h1 h2) h3).trans
  rw [← add_div,← add_div,div_le_iff₀ hs,one_mul]
  exact hu

end VLast7

#print axioms VLast7.ex523
