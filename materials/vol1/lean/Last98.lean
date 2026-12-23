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
def gap98 (a b c : ℝ) := (a*b+b*c+c*a)*((2*a+b)^2*(2*b+c)^2 + (2*b+c)^2*(2*c+a)^2 + (2*c+a)^2*(2*a+b)^2) - (2*a+b)^2*(2*b+c)^2*(2*c+a)^2
private theorem case98_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap98 (x+y+z) (y+z) z := by
  unfold gap98
  rcases le_total y x with h | h
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
private theorem case98_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap98 (y+z) (x+y+z) z := by
  unfold gap98
  ring_nf
  positivity
theorem nonneg98 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap98 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap98 u v w := by
    rcases le_total v u with h | h
    · convert case98_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case98_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap98
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap98
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap98
      ring
theorem q98 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 1/(a*b+b*c+c*a) ≤ 1/(2*a+b)^2+1/(2*b+c)^2+1/(2*c+a)^2 := by
  have g := nonneg98 a b c ha.le hb.le hc.le
  unfold gap98 at g
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]


end Last

#print axioms Last.nonneg98
#print axioms Last.q98
