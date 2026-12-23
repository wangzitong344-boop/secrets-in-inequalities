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
namespace V7B7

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

theorem ex788 (a b c u : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h1 : 0<a+b) (h2 : 0<b+c) (h3 : 0<c+a) (hu : u^3 = 4) :
    (a^3+b^3+c^3)/(a^2*b+b^2*c+c^2*a)+3*(3/u-1)*a*b*c/((a*b^2+b*c^2+c*a^2))
      ≥ 1+(3/u-1) := by
  let r := 2/u
  have hu' : 0<u := by
    by_contra! hn
    nlinarith only [hu,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) hn]
  have hsq : r^3=2 := by dsimp [r]; rw [div_pow,hu]; norm_num
  have hr : 0<r := by dsimp [r]; positivity
  have hhi : r ≤ 127/100 := by
    by_contra! hn
    have h' := pow_lt_pow_left₀ hn (by norm_num : (0:ℝ) ≤ 127/100) (by norm_num : 3 ≠ 0)
    linarith
  let P := fun t a b c : ℝ =>
    (2*(a^3+b^3+c^3)-3*t*(a^2*b+b^2*c+c^2*a))*(a*b^2+b*c^2+c*a^2) +
      (3*t-2)*3*a*b*c*(a^2*b+b^2*c+c^2*a)
  let d := 127/100-r
  have hd : 0≤d := sub_nonneg.mpr hhi
  have he : 127/100-d=r := by dsimp [d]; ring
  have hp : 0 ≤ P r a b c := by
    apply cyclicGap (P r) _ _ _ a b c ha hb hc
    · intro u v w; dsimp [P]; ring
    · intro x y z hx hy hz
      have hh : 0 ≤ P (127/100-d) (x+y+z) (y+z) z-P (127/100-d) (x+y) y 0 := by
        dsimp [P]; ring_nf; positivity
      rw [he] at hh
      have h7 : 0 ≤ P r (x+y) y 0 := by
        convert (show 0 ≤ 2*y^2*(x+y)*(x+y*(1-r))^2*(x+y*(r/2+1)) by positivity) using 1
        dsimp [P]
        linear_combination -y^5*(x+y)*hsq
      exact h7.trans (sub_nonneg.mp hh)
    · intro x y z hx hy hz
      have hh : 0 ≤ P (127/100-d) (y+z) (x+y+z) z := by
        dsimp [P]; ring_nf; positivity
      rwa [he] at hh
  have hq : 0<a^2*b+b^2*c+c^2*a := by
    rcases ha.eq_or_lt with h|h
    · have hb' : 0<b := by linarith
      have hc' : 0<c := by linarith
      positivity
    · rcases hb.eq_or_lt with hh|hh
      · have hc' : 0<c := by linarith
        positivity
      · positivity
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
  rw [← mul_nonneg_iff_of_pos_right
    (show (0:ℝ)<2*(a*b^2+b*c^2+c*a^2)*(a^2*b+b^2*c+c^2*a) by positivity)]
  convert hp using 1
  dsimp [P,r]
  field_simp
  ring

end V7B7

#print axioms V7B7.ex788
