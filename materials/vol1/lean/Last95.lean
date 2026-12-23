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
def gap95 (a b c : ℝ) := (a^3+b^3+c^3)^2 - 2*(a^5*b+b^5*c+c^5*a) - a*b*c*(a^3+b^3+c^3)
private theorem case95_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap95 (x+y+z) (y+z) z := by
  unfold gap95
  rcases le_total y x with h | h
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    rcases le_total z t0 with h | h
    · obtain ⟨t1, ht1, he⟩ := exists_nonneg_add_of_le h
      rw [← he]
      ring_nf
      positivity
    · obtain ⟨t1, ht1, he⟩ := exists_nonneg_add_of_le h
      rw [← he]
      rcases le_total t1 t0 with h | h
      · obtain ⟨t2, ht2, he⟩ := exists_nonneg_add_of_le h
        rw [← he]
        ring_nf
        positivity
      · obtain ⟨t2, ht2, he⟩ := exists_nonneg_add_of_le h
        rw [← he]
        rcases le_total t2 y with h | h
        · obtain ⟨t3, ht3, he⟩ := exists_nonneg_add_of_le h
          rw [← he]
          ring_nf
          positivity
        · obtain ⟨t3, ht3, he⟩ := exists_nonneg_add_of_le h
          rw [← he]
          rcases le_total t3 y with h | h
          · obtain ⟨t4, ht4, he⟩ := exists_nonneg_add_of_le h
            rw [← he]
            ring_nf
            positivity
          · obtain ⟨t4, ht4, he⟩ := exists_nonneg_add_of_le h
            rw [← he]
            rcases le_total y t0 with h | h
            · obtain ⟨t5, ht5, he⟩ := exists_nonneg_add_of_le h
              rw [← he]
              ring_nf
              positivity
            · obtain ⟨t5, ht5, he⟩ := exists_nonneg_add_of_le h
              rw [← he]
              ring_nf
              positivity
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    rcases le_total z x with h | h
    · obtain ⟨t1, ht1, he⟩ := exists_nonneg_add_of_le h
      rw [← he]
      ring_nf
      positivity
    · obtain ⟨t1, ht1, he⟩ := exists_nonneg_add_of_le h
      rw [← he]
      rcases le_total t1 x with h | h
      · obtain ⟨t2, ht2, he⟩ := exists_nonneg_add_of_le h
        rw [← he]
        ring_nf
        positivity
      · obtain ⟨t2, ht2, he⟩ := exists_nonneg_add_of_le h
        rw [← he]
        ring_nf
        positivity
private theorem case95_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap95 (y+z) (x+y+z) z := by
  unfold gap95
  ring_nf
  positivity
theorem nonneg95 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap95 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap95 u v w := by
    rcases le_total v u with h | h
    · convert case95_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case95_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap95
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap95
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap95
      ring
theorem q95 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 2*(a^5*b+b^5*c+c^5*a)+a*b*c*(a^3+b^3+c^3) ≤ (a^3+b^3+c^3)^2 := by
  have g := nonneg95 a b c ha.le hb.le hc.le
  unfold gap95 at g
  linarith only [g]


end Last

#print axioms Last.nonneg95
#print axioms Last.q95
