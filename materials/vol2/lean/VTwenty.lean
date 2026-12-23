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
namespace Rev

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


private theorem lower20 (t u : ℝ) (ht : 0≤t) (hu : 0≤u) :
    √3*(t^3+t*u^2-2*u^3) ≤ 2*(t^2-u^2)*√(t^2+2*u^2) := by
  let E := 2*(t+u)*√(t^2+2*u^2)
  let F := √3*(t^2+t*u+2*u^2)
  have eq : E^2-F^2=(t-u)*(t^3+3*t^2*u+4*u^3) := by
    unfold E F
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ t^2+2*u^2 by positivity), mul_pow (√3),
      Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    ring
  have v : 0 ≤ (t-u)*(E-F) := by
    by_cases h : 0<E+F
    · apply nonneg_of_mul_nonneg_left _ h
      have g : 0 ≤ (t-u)^2*(t^3+3*t^2*u+4*u^3) := by positivity
      linarith only [g, show (t-u)*(E^2-F^2)=(t-u)*((t-u)*(t^3+3*t^2*u+4*u^3)) by rw [eq]]
    have pe : 0≤E := by unfold E; positivity
    have pf : 0≤F := by unfold F; positivity
    rw [show E-F=0 by linarith];simp
  unfold E F at v
  linarith only [v]
private def Q20 (x y z : ℝ) :=
  x^6+y^6+z^6+3*x^2*y^2*z^2-2*((x*y)^3+(y*z)^3+(z*x)^3)
private theorem aux20 (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    0 ≤ ((x^2)^2-y^2*z^2)*√((x^2)^2+2*y^2*z^2) +
      ((y^2)^2-z^2*x^2)*√((y^2)^2+2*z^2*x^2) +
      ((z^2)^2-x^2*y^2)*√((z^2)^2+2*x^2*y^2) := by
  have g := cyclicGap Q20 (by intros;unfold Q20;ring)
    (by intros;unfold Q20;ring_nf;positivity) (by intros;unfold Q20;ring_nf;positivity) x y z hx hy hz
  have f (a b c : ℝ) (hb : 0≤b) (hc : 0≤c) := lower20 (a^2) (b*c) (sq_nonneg _) (mul_nonneg hb hc)
  have e := f x y z hy hz
  have j := f y z x hz hx
  have k := f z x y hx hy
  rw [mul_pow y z 2,←mul_assoc (2:ℝ) (y^2) (z^2)] at e
  rw [mul_pow z x 2,←mul_assoc (2:ℝ) (z^2) (x^2)] at j
  rw [mul_pow x y 2,←mul_assoc (2:ℝ) (x^2) (y^2)] at k
  unfold Q20 at g
  linarith only [e,j,k,mul_nonneg (Real.sqrt_nonneg 3) g]
theorem q1_20 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    0 ≤ (a^2-b*c)*√(a^2+2*b*c)+(b^2-c*a)*√(b^2+2*c*a)+(c^2-a*b)*√(c^2+2*a*b) := by
  simpa only [Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hc] using
    aux20 (√a) (√b) (√c) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
end Rev

#print axioms Rev.q1_20
