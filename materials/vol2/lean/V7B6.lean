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
namespace V7B6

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

theorem ex787 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h1 : 0<a+b) (h2 : 0<b+c) (h3 : 0<c+a) :
    a/(b+c)+b/(c+a)+c/(a+b) ≥ (2*√2-1)/2*((a^2*b+b^2*c+c^2*a)/(a*b^2+b*c^2+c*a^2)-1)+3/2 := by
  let P := fun t a b c : ℝ =>
    (2*(a*(a+b)*(c+a)+b*(b+c)*(a+b)+c*(c+a)*(b+c))-3*(a+b)*(b+c)*(c+a))*
      (a*b^2+b*c^2+c*a^2)-(2*t-1)*((a^2*b+b^2*c+c^2*a)-(a*b^2+b*c^2+c*a^2))*(a+b)*(b+c)*(c+a)
  have hsq := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hhi : √2 ≤ 71/50 := by nlinarith
  have hnn : 0≤3-2*√2 := by linarith
  let d := 71/50-√2
  have hd : 0≤d := sub_nonneg.mpr hhi
  have he : 71/50-d=√2 := by dsimp [d]; ring
  have hp : 0 ≤ P (√2) a b c := by
    apply cyclicGap (P (√2)) _ _ _ a b c ha hb hc
    · intro u v w; dsimp [P]; ring
    · intro x y z hx hy hz
      have hh : 0 ≤ P (71/50-d) (x+y+z) (y+z) z-P (71/50-d) (x+y) y 0 := by
        dsimp [P]; ring_nf; positivity
      rw [he] at hh
      have h7 : 0 ≤ P (√2) (x+y) y 0 := by
        convert (show 0 ≤ (3-2*√2)*y^2*(x+y)*(x+2*y)*(x+y*(-√2-1))^2 by positivity) using 1
        dsimp [P]
        linear_combination -y^3*(x+y)*(x+2*y)*(-2*√2*y+4*x-y)*hsq
      exact h7.trans (sub_nonneg.mp hh)
    · intro x y z hx hy hz; dsimp [P]; ring_nf; positivity
  have hq2 : 0<a*b^2+b*c^2+c*a^2 := by
    rcases ha.eq_or_lt with h|h
    · have hb' : 0<b := by linarith
      have hc' : 0<c := by linarith
      positivity
    · rcases hb.eq_or_lt with hh|hh
      · have hc' : 0<c := by linarith
        positivity
      · positivity
  apply le_of_sub_nonneg
  rw [← mul_nonneg_iff_of_pos_right (show (0:ℝ)<2*(a+b)*(b+c)*(c+a)*(a*b^2+b*c^2+c*a^2) by positivity)]
  convert hp using 1
  dsimp [P]
  field_simp
  ring

end V7B6

#print axioms V7B6.ex787
