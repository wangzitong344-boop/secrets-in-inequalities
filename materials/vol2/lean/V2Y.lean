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
namespace V2Y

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


private noncomputable def Gexq8u (a b c : ℝ) := a^3 - 3*a*b*c + b^3 + c^3
theorem exq8u (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    0 ≤ (a^3+b^3+c^3)-3*(a*b*c) := by
  have g := cyclicGap Gexq8u (by intros; unfold Gexq8u; ring) (by
      intro x y z hx hy hz
      unfold Gexq8u
      ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gexq8u
      ring_nf; positivity) a b c ha hb hc
  unfold Gexq8u at g
  linarith only [g]

private noncomputable def Gexq8 (a b c : ℝ) := -54*a^2*b^2*c^2 - 21*a*b*c*(a^3 - 3*a*b*c + b^3 + c^3) + 2*(a^2 + b^2 + c^2)^3 - 2*(a^3 - 3*a*b*c + b^3 + c^3)^2
theorem exq8 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    2*((a^3+b^3+c^3)-3*(a*b*c))^2+54*(a*b*c)^2+21*((a^3+b^3+c^3)-3*(a*b*c))*(a*b*c) ≤ 2*(a^2+b^2+c^2)^3 := by
  have g := cyclicGap Gexq8 (by intros; unfold Gexq8; ring) (by
      intro x y z hx hy hz
      unfold Gexq8
      ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gexq8
      ring_nf; positivity) a b c ha hb hc
  unfold Gexq8 at g
  linarith only [g]
private theorem base (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h : a^2+b^2+c^2=1) (k : ℝ) :
    a^3+b^3+c^3+k*(a*b*c) ≤ max 1 ((k+3)/(3*√3)) := by
  have h3 : (√3)^2=3 := Real.sq_sqrt (by norm_num)
  have h4 : 0<√3 := by positivity
  have h5 : 12*√3 ≤ 21 := by nlinarith
  let t := a*b*c
  let u := a^3+b^3+c^3-3*t
  have ht : 0≤t := by unfold t; positivity
  have hu : 0≤u := exq8u a b c ha hb hc
  have m := exq8 a b c ha hb hc
  rw [h] at m
  change 2*u^2+54*t^2+21*u*t ≤ 2*(1:ℝ)^3 at m
  have g : (u+3*√3*t)^2 ≤ 1 := by
    linarith only [m,mul_le_mul_of_nonneg_right h5 (mul_nonneg hu ht),congrArg (fun r : ℝ => r*t^2) h3]
  have j : u+3*√3*t≤1 := by nlinarith only [g]
  rcases le_total (k+3) (3*√3) with i|i
  · apply le_trans _ (le_max_left _ _)
    unfold u at j
    change _+k*t ≤ _
    linarith only [j,mul_le_mul_of_nonneg_right i ht]
  apply le_trans _ (le_max_right _ _)
  rw [le_div_iff₀ (by positivity)]
  have p := mul_le_mul_of_nonneg_left j (show 0≤k+3 by linarith)
  have q := mul_le_mul_of_nonneg_right i hu
  unfold u at p q
  change (_+k*t)*_ ≤ _
  linarith only [p,q]
theorem q8 (a b c k : ℝ) (hk : 0≤k) (h : a^2+b^2+c^2=1) :
    a^3+b^3+c^3+k*a*b*c ≤ max 1 ((k+3)/(3*√3)) := by
  have j : |a|^2+|b|^2+|c|^2=1 := by simpa only [sq_abs] using h
  apply le_trans _ (base _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) j k)
  have u (x : ℝ) : x^3 ≤ |x|^3 := by rw [← abs_pow]; exact le_abs_self _
  have v := le_abs_self (a*b*c)
  rw [abs_mul,abs_mul] at v
  linarith only [u a,u b,u c,mul_le_mul_of_nonneg_left v hk]
end V2Y

#print axioms V2Y.exq8u
#print axioms V2Y.exq8
#print axioms V2Y.q8
