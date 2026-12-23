import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 30000000
set_option maxRecDepth 8000
namespace V2AB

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


private noncomputable def Gexq22 (a b c : ℝ) := 22*a*(a + 2*b)*(2*a + c)*(b + 2*c)*(a + 3*b + 5*c)*(3*a + 5*b + c)*(5*a + b + 3*c) - 3*a*(2*a + c)*(b + 2*c)*(a + 3*b + 5*c)*(5*a + b + 3*c)*(4*(a + 2*b)^2 + 13*(a + 2*b)*(a + b + c) + (a + b + c)^2) + 22*b*(a + 2*b)*(2*a + c)*(b + 2*c)*(a + 3*b + 5*c)*(3*a + 5*b + c)*(5*a + b + 3*c) - 3*b*(a + 2*b)*(2*a + c)*(3*a + 5*b + c)*(5*a + b + 3*c)*(4*(b + 2*c)^2 + 13*(b + 2*c)*(a + b + c) + (a + b + c)^2) + 22*c*(a + 2*b)*(2*a + c)*(b + 2*c)*(a + 3*b + 5*c)*(3*a + 5*b + c)*(5*a + b + 3*c) - 3*c*(a + 2*b)*(b + 2*c)*(a + 3*b + 5*c)*(3*a + 5*b + c)*(4*(2*a + c)^2 + 13*(2*a + c)*(a + b + c) + (a + b + c)^2)
theorem exq22 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    9*(a*(4*(a+2*b)^2+13*(a+2*b)*(a+b+c)+(a+b+c)^2)/(6*(a+2*b)*(2*(a+2*b)+(a+b+c))) + b*(4*(b+2*c)^2+13*(b+2*c)*(a+b+c)+(a+b+c)^2)/(6*(b+2*c)*(2*(b+2*c)+(a+b+c))) + c*(4*(c+2*a)^2+13*(c+2*a)*(a+b+c)+(a+b+c)^2)/(6*(c+2*a)*(2*(c+2*a)+(a+b+c)))) ≤ 11*(a+b+c) := by
  have g := cyclicGap Gexq22 (by intros; unfold Gexq22; ring) (by
      intro x y z hx hy hz
      unfold Gexq22
      ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gexq22
      ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gexq22 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]
private theorem bd (a t : ℝ) (ha : 0<a) (ht : 0<t) :
    a/√t ≤ a*(4*t^2+13*t*1+1^2)/(6*t*(2*t+1)) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have u := mul_nonneg (mul_nonneg ha.le (sqrt_nonneg t))
    (mul_nonneg (sq_nonneg (√t-1)) (sq_nonneg (2*√t-1)))
  have e : (√t)^2=t := sq_sqrt ht.le
  have f : (√t)^3=t*√t := by rw [pow_succ,e]
  have g : (√t)^4=t^2 := by rw [show 4=2*2 by rfl,pow_mul,e]
  have i : (√t)^5=t^2*√t := by rw [pow_succ,g]
  linarith only [u,congrArg (fun x : ℝ => a*x) e,congrArg (fun x : ℝ => a*x) f,
    congrArg (fun x : ℝ => a*x) g,congrArg (fun x : ℝ => a*x) i]
theorem q22 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a+b+c=1) :
    a/√(a+2*b)+b/√(b+2*c)+c/√(c+2*a) ≤ √(3/2) := by
  have m := exq22 a b c ha hb hc
  rw [h] at m
  have n : (11:ℝ)/9 ≤ √(3/2) := by
    nlinarith only [sqrt_nonneg (3/2),sq_sqrt (show 0≤(3:ℝ)/2 by norm_num)]
  linarith only [n,m,bd a (a+2*b) ha (by positivity),bd b (b+2*c) hb (by positivity),bd c (c+2*a) hc (by positivity)]
end V2AB

#print axioms V2AB.exq22
#print axioms V2AB.q22
