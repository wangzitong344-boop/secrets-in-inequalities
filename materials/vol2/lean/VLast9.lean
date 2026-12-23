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
namespace VLast9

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

theorem ex148 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    √(a/(8*b+c))+√(b/(8*c+a))+√(c/(8*a+b)) ≥ 1 := by
  let D := fun y z : ℝ => 6*y^2+2*y*z+z^2
  let P := fun x y z : ℝ =>
    x*(2*y+z)*D z x*D x y + y*(2*z+x)*D x y*D y z +
      z*(2*x+y)*D y z*D z x - D y z*D z x*D x y
  have hp : 0 ≤ P (√a) (√b) (√c) := by
    apply cyclicGap P _ _ _ (√a) (√b) (√c) (by positivity) (by positivity) (by positivity)
    · intro u v w; dsimp [P,D]; ring
    · intro x y z hx hy hz; dsimp [P,D]; ring_nf; positivity
    · intro x y z hx hy hz; dsimp [P,D]; ring_nf; positivity
  have hD (x y : ℝ) (hx : 0<x) (hy : 0<y) : 0 < D (√x) (√y) := by dsimp [D]; positivity
  have h1 := hD a b ha hb
  have h2 := hD b c hb hc
  have h3 := hD c a hc ha
  have hh (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
      √x*(2*√y+√z)/D (√y) (√z) ≤ √(x/(8*y+z)) := by
    rw [Real.sqrt_div hx.le,div_le_div_iff₀ (hD y z hy hz) (by positivity),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp [D]
    have he := Real.sq_sqrt (show 0≤8*y+z by positivity)
    linarith only [sq_nonneg (2*√y+√z-√(8*y+z)),he,Real.sq_sqrt hy.le,Real.sq_sqrt hz.le]
  apply le_trans _ (add_le_add (add_le_add (hh a b c ha hb hc) (hh b c a hb hc ha)) (hh c a b hc ha hb))
  apply le_of_sub_nonneg
  rw [← mul_nonneg_iff_of_pos_right (mul_pos (mul_pos h2 h3) h1)]
  convert hp using 1
  dsimp [P]
  field_simp
  ring

end VLast9

#print axioms VLast9.ex148
