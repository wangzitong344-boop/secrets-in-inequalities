import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace V5IMO

set_option maxHeartbeats 1600000

private lemma radical_term {x d : ℝ} (hx : 0 < x) (hd : 0 < d) (t : ℝ) (ht : 0 < t) :
    3*x*t^2 ≤ 2*t^3*(x/Real.sqrt d) + x*d := by
  have hr : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have he : x*Real.sqrt d*((Real.sqrt d)^2) = x*Real.sqrt d*d := by rw [Real.sq_sqrt hd.le]
  rw [← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ hr]
  linarith only [he, mul_nonneg (show 0 ≤ x*(2*t+Real.sqrt d) by positivity)
    (sq_nonneg (t-Real.sqrt d))]

private lemma radical_sum (a b c u v w : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h : a*u+b*v+c*w ≤ (a+b+c)^3) :
    1 ≤ a/Real.sqrt u+b/Real.sqrt v+c/Real.sqrt w := by
  have hs : 0 < a+b+c := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < 2*(a+b+c)^3 by positivity)
  linarith only [h, radical_term ha hu _ hs, radical_term hb hv _ hs, radical_term hc hw _ hs]

-- p.149 | 例5.2.1 整题，三项根式不等式
theorem ex521 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    1 ≤ a/Real.sqrt (a^2+8*b*c)+b/Real.sqrt (b^2+8*a*c)+c/Real.sqrt (c^2+8*a*b) := by
  apply radical_sum _ _ _ _ _ _ ha hb hc (by positivity) (by positivity) (by positivity)
  linarith only [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (c-a)),
    mul_nonneg hc.le (sq_nonneg (a-b))]


end V5IMO

#print axioms V5IMO.ex521
