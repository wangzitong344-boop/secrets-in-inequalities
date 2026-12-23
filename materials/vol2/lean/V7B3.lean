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
namespace V7B3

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

theorem q10 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h1 : 0<a+b) (h2 : 0<b+c) (h3 : 0<c+a) :
    a/(b+c)+b/(c+a)+c/(a+b)+(2*√2+1)/2*(a^3*b+b^3*c+c^3*a)/(a^2*b^2+b^2*c^2+c^2*a^2)
      ≥ 3/2+(2*√2+1)/2 := by
  let P := fun t a b c : ℝ =>
    (2*(a*(a+b)*(c+a)+b*(b+c)*(a+b)+c*(c+a)*(b+c))-3*(a+b)*(b+c)*(c+a))*
      (a^2*b^2+b^2*c^2+c^2*a^2) +
      (2*t+1)*(a^3*b+b^3*c+c^3*a-(a^2*b^2+b^2*c^2+c^2*a^2))*(a+b)*(b+c)*(c+a)
  have hsq := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hlo : 7/5 ≤ √2 := by nlinarith [Real.sqrt_nonneg 2]
  have hhi : √2 ≤ 71/50 := by nlinarith
  have hp : 0 ≤ P (√2) a b c := by
    apply cyclicGap (P (√2)) _ _ _ a b c ha hb hc
    · intro u v w; dsimp [P]; ring
    · intro x y z hx hy hz; dsimp [P]; ring_nf; positivity
    · intro x y z hx hy hz
      let T := fun t : ℝ => P t (y+z) (x+y+z) z-P t y (x+y) 0-8*x*y^3*z*(x-y/2)^2
      have h4 : 0 ≤ T (7/5) := by dsimp [T,P]; ring_nf; positivity
      have h5 : 0 ≤ T (71/50) := by dsimp [T,P]; ring_nf; positivity
      have h6 : 0 ≤ T (√2) := by
        convert mul_nonneg (by norm_num : (0:ℝ) ≤ 50) (add_nonneg
          (mul_nonneg (sub_nonneg.mpr hhi) h4) (mul_nonneg (sub_nonneg.mpr hlo) h5)) using 1
        dsimp [T,P]
        ring
      have h7 : 0 ≤ P (√2) y (x+y) 0 := by
        convert (show 0 ≤ 2*y^2*(x+y)^2*(x+2*y)*(x-√2*y/2)^2 by positivity) using 1
        dsimp [P]
        linear_combination -y^4*(x+y)^2*(x+2*y)/2*hsq
      have h8 : 0 ≤ 8*x*y^3*z*(x-y/2)^2 := by positivity
      dsimp [T] at h6
      rw [sub_sub] at h6
      exact (add_nonneg h7 h8).trans (sub_nonneg.mp h6)
  have hq : 0<a^2*b^2+b^2*c^2+c^2*a^2 := by
    rcases ha.eq_or_lt with h|h
    · have hb' : 0<b := by linarith
      have hc' : 0<c := by linarith
      positivity
    · rcases hb.eq_or_lt with hh|hh
      · have hc' : 0<c := by linarith
        positivity
      · positivity
  apply le_of_sub_nonneg
  rw [← mul_nonneg_iff_of_pos_right
    (show (0:ℝ)<2*(a+b)*(b+c)*(c+a)*(a^2*b^2+b^2*c^2+c^2*a^2) by positivity)]
  convert hp using 1
  dsimp [P]
  field_simp
  ring

end V7B3

#print axioms V7B3.q10
