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
namespace V7APP1

private theorem cyclicGap (G : ℝ → ℝ → ℝ → ℝ)
    (rot : ∀ a b c, G a b c = G b c a)
    (up : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ G (x+y+z) (y+z) z)
    (dn : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ G (y+z) (x+y+z) z)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ G a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ G u v w := by
    rcases le_total v u with h | h
    · convert up (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert dn (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · rw [← rot c a b]
      exact aux c a b hb j (j.trans h)
  · rcases le_total a b with j | j
    · rw [rot]
      exact aux b c a ha j h
    · rw [← rot c a b]
      exact aux c a b hb (j.trans h) j

theorem ex761 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    a/b+b/c+c/a ≥ (c+a)/(a+b)+(a+b)/(b+c)+(b+c)/(c+a) := by
  let P := fun a b c : ℝ => (a^2*c+b^2*a+c^2*b)*(a+b)*(b+c)*(c+a)-a*b*c*((c+a)^2*(b+c)+(a+b)^2*(c+a)+(b+c)^2*(a+b))
  have hp : 0 ≤ P a b c := by
    apply cyclicGap P _ _ _ a b c ha.le hb.le hc.le
    · intro a b c; dsimp [P]; ring
    · intro x y z hx hy hz; dsimp [P]; ring_nf; positivity
    · intro x y z hx hy hz; dsimp [P]; ring_nf; positivity
  change ((c+a)/(a+b)+(a+b)/(b+c)+(b+c)/(c+a)) ≤ (a/b+b/c+c/a)
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right (show (0:ℝ) < a*b*c*(a+b)*(b+c)*(c+a) by positivity)]
  convert hp using 1
  dsimp [P]
  field_simp
  <;> ring

theorem ex771 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    (c+a)/(a+b)+(a+b)/(b+c)+(b+c)/(c+a)+3*(a*b+b*c+c*a)/(a+b+c)^2 ≥ 4 := by
  have hs : 0 < a+b+c := by linarith
  have hac : 0 < a+c := by linarith
  have h1 : 0 < c+2*b := by linarith
  have h2 : 0 < a+2*c := by linarith
  have h3 : 0 < b+2*a := by linarith
  let P := fun a b c : ℝ => ((c+a)^2*(b+c)+(a+b)^2*(c+a)+(b+c)^2*(a+b))*(a+b+c)^2+(3*(a*b+b*c+c*a)-4*(a+b+c)^2)*(a+b)*(b+c)*(c+a)
  have hp : 0 ≤ P a b c := by
    apply cyclicGap P _ _ _ a b c ha hb hc
    · intro a b c; dsimp [P]; ring
    · intro x y z hx hy hz; dsimp [P]; ring_nf; positivity
    · intro x y z hx hy hz; dsimp [P]; ring_nf; positivity
  change (4) ≤ ((c+a)/(a+b)+(a+b)/(b+c)+(b+c)/(c+a)+3*(a*b+b*c+c*a)/(a+b+c)^2)
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right (show (0:ℝ) < (a+b)*(b+c)*(c+a)*(a+b+c)^2 by positivity)]
  convert hp using 1
  dsimp [P]
  field_simp
  <;> ring

theorem ex772 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    a^2/b^2+b^2/c^2+c^2/a^2+8*(a*b+b*c+c*a)/(a^2+b^2+c^2) ≥ 11 := by
  let P := fun a b c : ℝ => (a^4*c^2+b^4*a^2+c^4*b^2)*(a^2+b^2+c^2)+(8*(a*b+b*c+c*a)-11*(a^2+b^2+c^2))*a^2*b^2*c^2
  have hp : 0 ≤ P a b c := by
    apply cyclicGap P _ _ _ a b c ha.le hb.le hc.le
    · intro a b c; dsimp [P]; ring
    · intro x y z hx hy hz; dsimp [P]; ring_nf; positivity
    · intro x y z hx hy hz; dsimp [P]; ring_nf; positivity
  change (11) ≤ (a^2/b^2+b^2/c^2+c^2/a^2+8*(a*b+b*c+c*a)/(a^2+b^2+c^2))
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right (show (0:ℝ) < a^2*b^2*c^2*(a^2+b^2+c^2) by positivity)]
  convert hp using 1
  dsimp [P]
  field_simp
  <;> ring

end V7APP1

#print axioms V7APP1.ex761
#print axioms V7APP1.ex771
#print axioms V7APP1.ex772
