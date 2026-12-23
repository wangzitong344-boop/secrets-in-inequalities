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
namespace VParam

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


private def F3 (k a b c : ℝ) := ((1)*(k*b^2+c*a)*(k*c^2+a*b)+(1)*(k*c^2+a*b)*(k*a^2+b*c)+(1)*(k*a^2+b*c)*(k*b^2+c*a))*(k+1)*(a*b+b*c+c*a)-9*(k*a^2+b*c)*(k*b^2+c*a)*(k*c^2+a*b)
private def E3 (k x y : ℝ) := (k*(3*k^2-17*k+7))*x^2*y^4+k*(k^2-6*k+2)*(3*x*y^5+y^6)
private theorem u3 (k x y z : ℝ) (hk : 3+√7 ≤ k) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    0 ≤ F3 k (x+y+z) (y+z) z := by
  have eq := Real.sq_sqrt (show (0:ℝ)≤7 by norm_num)
  have ps := Real.sqrt_nonneg 7
  have lo : 5 ≤ k := by nlinarith
  have hp : 0<k := by linarith
  have u : 0 ≤ k^2-6*k+2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ k-3+√7 by linarith)]
  have g : 0 ≤ E3 k x y := by
    have p : 0≤k*(3*k^2-17*k+7) := by exact mul_nonneg hp.le (by nlinarith)
    unfold E3
    exact add_nonneg (mul_nonneg (mul_nonneg p (sq_nonneg x)) (by positivity))
      (mul_nonneg (mul_nonneg (by positivity) u) (by positivity))
  have v (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ F3 (5+t) (x+y+z) (y+z) z-E3 (5+t) x y := by
    unfold F3 E3
    ring_nf
    positivity
  have h := v (k-5) (by linarith)
  rw [show (5:ℝ)+(k-5)=k by ring] at h
  linarith only [g,h]
theorem ex1312 (a b c k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hq : 0<a*b+b*c+c*a)
    (hk : 3+√7 ≤ k) : 9/((k+1)*(a*b+b*c+c*a)) ≤ (1)/(k*a^2+b*c)+(1)/(k*b^2+c*a)+(1)/(k*c^2+a*b) := by
  have kp : 0<k := by linarith [Real.sqrt_nonneg 7]
  have pos (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (h : 0<x*y+y*z+z*x) : 0<k*x^2+y*z := by
    rcases hx.eq_or_lt with h1|h1
    · subst x; simpa using h
    positivity
  have t1 := pos a b c ha hb hc hq
  have t2 := pos b c a hb hc ha (by linarith)
  have t3 := pos c a b hc ha hb (by linarith)
  have g := cyclicGap (F3 k) (by intros; unfold F3; ring) (fun x y z => u3 k x y z hk)
    (by intro x y z hx hy hz; rw [show F3 k (y+z) (x+y+z) z=F3 k (x+y+z) (y+z) z by unfold F3; ring]; exact u3 k x y z hk hx hy hz)
    a b c ha hb hc
  unfold F3 at g
  field_simp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [g]

private def F2 (k a b c : ℝ) := ((a*b+b*c+c*a+b*c)*(k*b^2+c*a)*(k*c^2+a*b)+(a*b+b*c+c*a+c*a)*(k*c^2+a*b)*(k*a^2+b*c)+(a*b+b*c+c*a+a*b)*(k*a^2+b*c)*(k*b^2+c*a))*(k+1)-12*(k*a^2+b*c)*(k*b^2+c*a)*(k*c^2+a*b)
private def E2 (k x y : ℝ) := (k*(2*k-7)*(3*k-1))*x^2*y^4+2*k*(k^2-4*k+1)*(3*x*y^5+y^6)
private theorem u2 (k x y z : ℝ) (hk : 2+√3 ≤ k) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    0 ≤ F2 k (x+y+z) (y+z) z := by
  have eq := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have ps := Real.sqrt_nonneg 3
  have lo : 3 ≤ k := by nlinarith
  have hp : 0<k := by linarith
  have u : 0 ≤ k^2-4*k+1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ k-2+√3 by linarith)]
  have g : 0 ≤ E2 k x y := by
    have p : 0≤k*(2*k-7)*(3*k-1) := by exact mul_nonneg (mul_nonneg hp.le (by nlinarith)) (by linarith)
    unfold E2
    exact add_nonneg (mul_nonneg (mul_nonneg p (sq_nonneg x)) (by positivity))
      (mul_nonneg (mul_nonneg (by positivity) u) (by positivity))
  have v (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ F2 (3+t) (x+y+z) (y+z) z-E2 (3+t) x y := by
    unfold F2 E2
    ring_nf
    positivity
  have h := v (k-3) (by linarith)
  rw [show (3:ℝ)+(k-3)=k by ring] at h
  linarith only [g,h]
theorem q1_21 (a b c k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hq : 0<a*b+b*c+c*a)
    (hk : 2+√3 ≤ k) : 12/(k+1) ≤ (a*b+b*c+c*a+b*c)/(k*a^2+b*c)+(a*b+b*c+c*a+c*a)/(k*b^2+c*a)+(a*b+b*c+c*a+a*b)/(k*c^2+a*b) := by
  have kp : 0<k := by linarith [Real.sqrt_nonneg 3]
  have pos (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (h : 0<x*y+y*z+z*x) : 0<k*x^2+y*z := by
    rcases hx.eq_or_lt with h1|h1
    · subst x; simpa using h
    positivity
  have t1 := pos a b c ha hb hc hq
  have t2 := pos b c a hb hc ha (by linarith)
  have t3 := pos c a b hc ha hb (by linarith)
  have g := cyclicGap (F2 k) (by intros; unfold F2; ring) (fun x y z => u2 k x y z hk)
    (by intro x y z hx hy hz; rw [show F2 k (y+z) (x+y+z) z=F2 k (x+y+z) (y+z) z by unfold F2; ring]; exact u2 k x y z hk hx hy hz)
    a b c ha hb hc
  unfold F2 at g
  field_simp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [g]

theorem q1_21orig (a b c k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hq : a*b+b*c+c*a=1) (hk : 2+√3 ≤ k) :
    12/(k+1) ≤ (1+a*b)/(k*c^2+a*b)+(1+b*c)/(k*a^2+b*c)+(1+c*a)/(k*b^2+c*a) := by
  have g := q1_21 a b c k ha hb hc (by linarith) hk
  rw [hq] at g
  linarith only [g]
end VParam

#print axioms VParam.ex1312
#print axioms VParam.q1_21
#print axioms VParam.q1_21orig
