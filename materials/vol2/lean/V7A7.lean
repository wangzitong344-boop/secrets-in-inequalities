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
namespace V7APP7

private theorem ordered4 (G : ℝ → ℝ → ℝ → ℝ → ℝ)
    (r : ∀ a b c d, G a b c d = G b c d a)
    (s : ∀ a b c d, G a b c d = G b a c d)
    (p : ∀ x y z w, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ w → 0 ≤ G (x+y+z+w) (y+z+w) (z+w) w)
    (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : 0 ≤ G a b c d := by
  have t (x y z w) : G x y z w = G x z y w :=
    (r x y z w).trans ((s y z w x).trans (r x z y w).symm)
  have u (x y z w) : G x y z w = G x y w z :=
    (r x y z w).trans ((t y z w x).trans (r x y w z).symm)
  have f (x y z w : ℝ) (hw : 0 ≤ w) (h1 : z ≤ y) (h2 : w ≤ z) (h3 : w ≤ x)
      (h4 : z ≤ x) : 0 ≤ G x y z w := by
    rcases le_total y x with h | h
    · convert p (x-y) (y-z) (z-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr h1)
        (sub_nonneg.mpr h2) hw using 2 <;> ring
    · rw [s]
      convert p (y-x) (x-z) (z-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr h4)
        (sub_nonneg.mpr h2) hw using 2 <;> ring
  have g (x y z w : ℝ) (hw : 0 ≤ w) (h1 : y ≤ x) (h2 : w ≤ z) (h3 : w ≤ y) :
      0 ≤ G x y z w := by
    rcases le_total z y with h | h
    · exact f x y z w hw h h2 (h3.trans h1) (h.trans h1)
    · rw [t]
      exact f x z y w hw h h3 (h3.trans h1) h1
  have j (x y z w : ℝ) (hw : 0 ≤ w) (h1 : w ≤ x) (h2 : w ≤ y) (h3 : w ≤ z) :
      0 ≤ G x y z w := by
    rcases le_total y x with h | h
    · exact g x y z w hw h h3 h2
    · rw [s]
      exact g y x z w hw h h3 h1
  have m (x y z w : ℝ) (hz : 0 ≤ z) (hw : 0 ≤ w) (h1 : z ≤ x) (h2 : z ≤ y) :
      0 ≤ G x y z w := by
    rcases le_total w z with h | h
    · exact j x y z w hw (h.trans h1) (h.trans h2) h
    · rw [u]
      exact j x y w z hz h1 h2 h
  have n (x y z w : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (h1 : y ≤ x) :
      0 ≤ G x y z w := by
    rcases le_total z y with h | h
    · exact m x y z w hz hw (h.trans h1) h
    · rw [t]
      exact m x z y w hy hw h1 h
  rcases le_total b a with h | h
  · exact n a b c d hb hc hd h
  · rw [s]
    exact n b a c d ha hc hd h


private def sum4 (a b c d : ℝ) := a+b+c+d
private def q4 (a b c d : ℝ) := a*b+b*c+c*a+a*d+b*d+c*d
private def r4 (a b c d : ℝ) := a*b*c+b*c*d+c*d*a+d*a*b
private noncomputable def P (a b c d : ℝ) : ℝ :=
  a*(a-1)^2+b*(b-1)^2+c*(c-1)^2+d*(d-1)^2+2*(1+4*√6/9)
  -(a^2+b^2+c^2+d^2-r4 a b c d)

private theorem reduces (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    0 ≤ P a b c d := by
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  have hp := Real.sqrt_nonneg 6
  have h6 : 2 ≤ √6 := by nlinarith
  have h1 (t : ℝ) (ht : 0≤t) : 0 ≤ P t 0 0 0 := by
    dsimp [P,r4]
    nlinarith only [ht,h6,mul_nonneg (sq_nonneg (t-2)) (show 0≤t+1 by positivity)]
  have h2 (t : ℝ) (ht : 0≤t) : 0 ≤ P t t 0 0 := by
    have hpos : 0≤3*t+2*√6-3 := by linarith
    dsimp [P,r4]
    nlinarith only [hh,congrArg (fun u : ℝ => u*t) hh,congrArg (fun u : ℝ => u*√6) hh,
      mul_nonneg hpos (sq_nonneg (-3*t+3+√6))]
  have h3 (t : ℝ) (ht : 0≤t) : 0 ≤ P t t t 0 := by
    dsimp [P,r4]
    nlinarith only [ht,h6,mul_nonneg (sq_nonneg (t-4/3)) (show 0≤4*t+5/3 by positivity)]
  have h4 (t : ℝ) (ht : 0≤t) : 0 ≤ P t t t t := by
    dsimp [P,r4]
    nlinarith only [ht,h6,mul_nonneg (sq_nonneg (t-1)) (show 0≤8*t+4 by positivity)]
  let s := sum4 a b c d
  let q := q4 a b c d
  let r := r4 a b c d
  rcases (show 0 ≤ s by dsimp [s,sum4]; positivity).eq_or_lt with h0 | hs
  · dsimp [s,sum4] at h0
    have ea : a=0 := by linarith
    have eb : b=0 := by linarith
    have ec : c=0 := by linarith
    have ed : d=0 := by linarith
    rw [ea,eb,ec,ed]
    exact h1 0 le_rfl
  rw [← mul_nonneg_iff_of_pos_left (show 0<s^3 by positivity)]
  rcases le_total (9*r) (s*q) with h | h
  · have h11 : 0 ≤ s^3-4*s*q+9*r := by
      apply ordered4 (fun x y z w => (sum4 x y z w)^3-4*(sum4 x y z w)*(q4 x y z w)+9*r4 x y z w)
        _ _ _ a b c d ha hb hc hd
      · intro x y z w; dsimp [sum4,q4,r4]; ring
      · intro x y z w; dsimp [sum4,q4,r4]; ring
      · intro x y z w hx hy hz hw; dsimp [sum4,q4,r4]; ring_nf; positivity
    have h12 : 0 ≤ 4*(s*q-9*r) := by linarith
    have h13 : 0 ≤ 27*r := by dsimp [r,r4]; positivity
    convert add_nonneg (add_nonneg (mul_nonneg h11 (h1 s hs.le))
      (mul_nonneg h12 (h2 (s/2) (by positivity)))) (mul_nonneg h13 (h3 (s/3) (by positivity))) using 1
    dsimp [s,q,r,sum4,q4,r4,P]
    ring
  · have h21 : 0 ≤ 3*s^3-11*s*q+18*r := by
      apply ordered4 (fun x y z w => 3*(sum4 x y z w)^3-11*(sum4 x y z w)*(q4 x y z w)+18*r4 x y z w)
        _ _ _ a b c d ha hb hc hd
      · intro x y z w; dsimp [sum4,q4,r4]; ring
      · intro x y z w; dsimp [sum4,q4,r4]; ring
      · intro x y z w hx hy hz hw; dsimp [sum4,q4,r4]; ring_nf; positivity
    have h22 : 0 ≤ 9*s*q-54*r := by
      apply ordered4 (fun x y z w => 9*(sum4 x y z w)*(q4 x y z w)-54*r4 x y z w)
        _ _ _ a b c d ha hb hc hd
      · intro x y z w; dsimp [sum4,q4,r4]; ring
      · intro x y z w; dsimp [sum4,q4,r4]; ring
      · intro x y z w hx hy hz hw; dsimp [sum4,q4,r4]; ring_nf; positivity
    have h23 : 0 ≤ 48*r-16/3*s*q := by linarith
    convert add_nonneg (add_nonneg (mul_nonneg (div_nonneg h21 (by norm_num : (0:ℝ)≤3)) (h1 s hs.le))
      (mul_nonneg h22 (h3 (s/3) (by positivity)))) (mul_nonneg h23 (h4 (s/4) (by positivity))) using 1
    dsimp [s,q,r,sum4,q4,r4,P]
    ring

theorem ex745 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    a*(a-1)^2+b*(b-1)^2+c*(c-1)^2+d*(d-1)^2+2*(1+√(32/27)) ≥
    a^2+b^2+c^2+d^2-(a*b*c+b*c*d+c*d*a+d*a*b) := by
  have hs : √(32/27) = 4*√6/9 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]
  rw [hs]
  exact sub_nonneg.mp (reduces a b c d ha hb hc hd)

end V7APP7

#print axioms V7APP7.ex745
