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
namespace V2V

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

private noncomputable def G (a b c : ℝ) :=
  (a^2+b^2+c^2)*((a+b)*(b+c)*(c+a)-8*a*b*c)-4*√2*a*b*c*(a^2+b^2+c^2-(a*b+b*c+c*a))
theorem q17 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    1+√2 ≤ (a*b+b*c+c*a)/(a^2+b^2+c^2)+(a+b)*(b+c)*(c+a)/(4*√2*a*b*c) := by
  have hr := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  have l : √2 ≤ 3/2 := by nlinarith
  have aux (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
      0 ≤ G (x+y+z) (y+z) z := by
    have p : 0≤17-6*√2 := by linarith
    have q : 0≤21-12*√2 := by linarith
    have u : 0≤6-4*√2 := by linarith
    have v : 0≤24-8*√2 := by linarith
    have w : 0≤14-8*√2 := by linarith
    have t : 0≤12-4*√2 := by linarith
    have I : 0 ≤ y^2*(5*x^3+(17-6*√2)*x*x*z+(21-12*√2)*x*z*z+(6-4*√2)*z^3)+
        y^3*(10*x^2+(24-8*√2)*x*z+(14-8*√2)*z^2)+y^4*(10*x+(12-4*√2)*z)+4*y^5 := by positivity
    have J : 0 ≤ 2*x^2*z*(x-(√2-1)*z+(1-√2/2)*y)^2+
        y*x*(x+2*z)*(x-(√2-1)*z)^2 := by positivity
    unfold G
    linarith only [I,J,congrArg (fun t : ℝ => x*z*t*(x*y^2+6*x*y*z+4*x*z^2+4*y*z^2)) hr]
  have g := cyclicGap G (by intros; unfold G; ring) aux (by
    intro x y z hx hy hz
    have k := aux x y z hx hy hz
    unfold G at k ⊢
    linarith only [k]) a b c ha.le hb.le hc.le
  unfold G at g
  field_simp
  try rw [le_div_iff₀ (by positivity)]
  linarith only [g,congrArg (fun u : ℝ => u*a*b*c*(a^2+b^2+c^2)) hr]
end V2V

#print axioms V2V.q17
