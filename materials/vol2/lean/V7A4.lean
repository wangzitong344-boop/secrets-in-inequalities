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
namespace V7APP4

private theorem case775 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hca : a ≤ c) (hcb : b ≤ c) :
    8+4*√2 ≤ (a+b)*(b+c)*(c+a)/(a*b*c)+4*√2*(a*b+b*c+c*a)/(a^2+b^2+c^2) := by
  have hr := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hs := Real.sq_sqrt (show (0:ℝ)≤a*b by positivity)
  have hm : 0 ≤ 2*(a^2+b^2+c^2)-4*√2*a*b := by
    nlinarith only [sq_nonneg (a-√2*b), congrArg (fun t : ℝ => t*b^2) hr,
      mul_nonneg (sub_nonneg.mpr hcb) (show 0 ≤ c+b by positivity)]
  have h1 : 2*√(a*b) ≤ a+b := by
    have hu := Real.sqrt_nonneg (a*b)
    nlinarith only [hs, sq_nonneg (a-b), ha, hb, hu]
  have hn : 0 ≤ (a+b)*(a^2+b^2+c^2)-4*√2*a*b*c := by
    have hi : 0 ≤ 2*a*b+c^2-2*√2*c*√(a*b) := by
      nlinarith only [sq_nonneg (√2 * √(a*b)-c), congrArg (fun t : ℝ => t*(√(a*b))^2) hr, hs]
    nlinarith only [mul_nonneg (show 0 ≤ a+b by positivity) (sq_nonneg (a-b)),
      mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 2*a*b+c^2 by positivity),
      mul_nonneg (Real.sqrt_nonneg (a*b)) hi, congrArg (fun t : ℝ => √2*c*t) hs]
  have hp := add_nonneg (mul_nonneg (mul_nonneg hc.le hm) (sq_nonneg (a-b)))
    (mul_nonneg hn (mul_nonneg (sub_nonneg.mpr hca) (sub_nonneg.mpr hcb)))
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right (show (0:ℝ) < a*b*c*(a^2+b^2+c^2) by positivity)]
  convert hp using 1
  field_simp
  ring

theorem ex775 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    8+4*√2 ≤ (a+b)*(b+c)*(c+a)/(a*b*c)+4*√2*(a*b+b*c+c*a)/(a^2+b^2+c^2) := by
  rcases le_total a b with h | h
  · rcases le_total b c with j | j
    · exact case775 a b c ha hb hc (h.trans j) j
    · convert case775 c a b hc ha hb j h using 1 <;> ring
  · rcases le_total a c with j | j
    · exact case775 a b c ha hb hc j (h.trans j)
    · convert case775 b c a hb hc ha h j using 1 <;> ring

end V7APP4

#print axioms V7APP4.ex775
