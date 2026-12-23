import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
open Finset
namespace VolOneA

def gap73 (a b c : ℝ) := ((a+b+c)^4*(2*(b+c+a)^4+81*b^2*c^2)*(2*(c+a+b)^4+81*c^2*a^2) + (b+c+a)^4*(2*(c+a+b)^4+81*c^2*a^2)*(2*(a+b+c)^4+81*a^2*b^2) + (c+a+b)^4*(2*(a+b+c)^4+81*a^2*b^2)*(2*(b+c+a)^4+81*b^2*c^2)) - 1*(2*(a+b+c)^4+81*a^2*b^2)*(2*(b+c+a)^4+81*b^2*c^2)*(2*(c+a+b)^4+81*c^2*a^2)
private theorem case73_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap73 (x+y+z) (y+z) z := by
  unfold gap73
  ring_nf
  positivity
private theorem case73_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap73 (y+z) (x+y+z) z := by
  unfold gap73
  ring_nf
  positivity
theorem nonneg73 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap73 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap73 u v w := by
    rcases le_total v u with h | h
    · convert case73_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> congr 1 <;> ring
    · convert case73_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> congr 1 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap73
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap73
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap73
      ring

theorem q73 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : a+b+c=3) :
    1 ≤ 1/(2+a^2*b^2)+1/(2+b^2*c^2)+1/(2+c^2*a^2) := by
  have g := nonneg73 a b c ha.le hb.le hc.le
  unfold gap73 at g
  rw [show b+c+a=3 by linarith,show c+a+b=3 by linarith,hs] at g
  field_simp
  try rw [le_div_iff₀ (by positivity)]
  linarith only [g]

end VolOneA

#print axioms VolOneA.nonneg73
#print axioms VolOneA.q73
