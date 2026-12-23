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
namespace V7B2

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

theorem q6 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (a^2/b+b^2/c+c^2/a)^2+(4*√2-5)*(a*b+b*c+c*a) ≥
    3*(a^3/b+b^3/c+c^3/a)+(4*√2-5)*(a^2+b^2+c^2) := by
  let P := fun a b c : ℝ =>
    3*(a^3*c+b^3*a+c^3*b)^2-9*(a^4*c+b^4*a+c^4*b)*a*b*c-
      2*(a^2+b^2+c^2-(a*b+b*c+c*a))*a^2*b^2*c^2
  let T := fun x y z : ℝ =>
    x^2*z^2*(3*x+8*z/3)*(x-z/3)^2*z +
    12*x^2*z^4*(y-z/18)^2 + x^2*y*z^3*(x-z)^2/3
  have ht (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      0 ≤ 3*T x y z := by dsimp [T]; positivity
  have hp : 0 ≤ P a b c := by
    apply cyclicGap P _ _ _ a b c ha.le hb.le hc.le
    · intro u v w; dsimp [P]; ring
    · intro x y z hx hy hz
      have hh : 0 ≤ P (x+y+z) (y+z) z - 3*T x y z := by dsimp [P,T]; ring_nf; positivity
      exact (ht x y z hx hy hz).trans (sub_nonneg.mp hh)
    · intro x y z hx hy hz
      have hh : 0 ≤ P (y+z) (x+y+z) z - 3*T x y z := by dsimp [P,T]; ring_nf; positivity
      exact (ht x y z hx hy hz).trans (sub_nonneg.mp hh)
  have hq : 0 ≤ a^2+b^2+c^2-(a*b+b*c+c*a) := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  have hr : 4*√2-5 ≤ 2/3 := by nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]
  have hh : 0 ≤ (a^2/b+b^2/c+c^2/a)^2-3*(a^3/b+b^3/c+c^3/a)-
      2/3*(a^2+b^2+c^2-(a*b+b*c+c*a)) := by
    rw [← mul_nonneg_iff_of_pos_right (show (0:ℝ) < 3*a^2*b^2*c^2 by positivity)]
    convert hp using 1
    dsimp [P]
    field_simp
    ring
  linarith only [hh,mul_nonneg (sub_nonneg.mpr hr) hq]

theorem q7b (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (a^3/b^2+b^3/c^2+c^3/a^2)^2+√3/2*(a*b+b*c+c*a) ≥
    (3+√3/2)*(a^4/b^2+b^4/c^2+c^4/a^2) := by
  let P := fun a b c : ℝ =>
    10*(a^5*c^2+b^5*a^2+c^5*b^2)^2-39*(a^6*c^2+b^6*a^2+c^6*b^2)*a^2*b^2*c^2+
      9*(a*b+b*c+c*a)*a^4*b^4*c^4
  have hp : 0 ≤ P a b c := by
    apply cyclicGap P _ _ _ a b c ha.le hb.le hc.le
    · intro u v w; dsimp [P]; ring
    · intro x y z hx hy hz; dsimp [P]; ring_nf; positivity
    · intro x y z hx hy hz; dsimp [P]; ring_nf; positivity
  have hq : 0 ≤ a^4/b^2+b^4/c^2+c^4/a^2-(a*b+b*c+c*a) := by
    have h1 (x y : ℝ) (hy : 0<y) : 2*x^2 ≤ x^4/y^2+y^2 := by
      rw [← sub_le_iff_le_add,le_div_iff₀ (show 0<y^2 by positivity)]
      nlinarith [sq_nonneg (x^2-y^2)]
    linarith only [h1 a b hb,h1 b c hc,h1 c a ha,sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  have hr : √3/2 ≤ 9/10 := by nlinarith [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]
  have hh : 0 ≤ (a^3/b^2+b^3/c^2+c^3/a^2)^2-39/10*(a^4/b^2+b^4/c^2+c^4/a^2)+
      9/10*(a*b+b*c+c*a) := by
    rw [← mul_nonneg_iff_of_pos_right (show (0:ℝ) < 10*a^4*b^4*c^4 by positivity)]
    convert hp using 1
    dsimp [P]
    field_simp
    ring
  linarith only [hh,mul_nonneg (sub_nonneg.mpr hr) hq]

end V7B2

#print axioms V7B2.q6
#print axioms V7B2.q7b
