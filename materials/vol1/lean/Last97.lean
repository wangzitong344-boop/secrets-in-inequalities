import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
namespace Last
def gap97 (a b c : ℝ) := 2*(a+b+c)*(a*(3*c^2+a*(a+b+c))*(3*a^2+b*(a+b+c)) + b*(3*a^2+b*(b+c+a))*(3*b^2+c*(b+c+a)) + c*(3*b^2+c*(c+a+b))*(3*c^2+a*(c+a+b))) - 3*(3*b^2+c*(a+b+c))*(3*c^2+a*(a+b+c))*(3*a^2+b*(a+b+c))
private theorem case97_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap97 (x+y+z) (y+z) z := by
  unfold gap97
  ring_nf
  positivity
private theorem case97_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap97 (y+z) (x+y+z) z := by
  unfold gap97
  ring_nf
  positivity
theorem nonneg97 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap97 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap97 u v w := by
    rcases le_total v u with h | h
    · convert case97_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case97_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap97
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap97
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap97
      ring
theorem q97 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : a+b+c=3) : 3/2 ≤ a/(b^2+c)+b/(c^2+a)+c/(a^2+b) := by
  have g := nonneg97 a b c ha.le hb.le hc.le
  unfold gap97 at g
  rw [hs, show b+c+a=3 by linarith, show c+a+b=3 by linarith] at g
  field_simp
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [g]


end Last

#print axioms Last.nonneg97
#print axioms Last.q97
