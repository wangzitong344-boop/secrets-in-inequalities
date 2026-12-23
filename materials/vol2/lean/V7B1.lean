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
namespace V7B1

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

theorem q3 (a b c k : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hk : 0≤k) (hu : k≤1) :
    (a+b+c)^2/(a*b+b*c+c*a) ≥ (a+k*c)/(a+k*b)+(b+k*a)/(b+k*c)+(c+k*b)/(c+k*a) := by
  let P := fun t a b c : ℝ =>
    (a+b+c)^2*(t*a+k*b)*(t*b+k*c)*(t*c+k*a) -
    (a*b+b*c+c*a)*((t*a+k*c)*(t*b+k*c)*(t*c+k*a) +
      (t*b+k*a)*(t*c+k*a)*(t*a+k*b)+(t*c+k*b)*(t*a+k*b)*(t*b+k*c))
  let z := 1-k
  have hz : 0≤z := by dsimp [z]; linarith
  have hp : 0 ≤ P (k+z) a b c := by
    apply cyclicGap (P (k+z)) _ _ _ a b c ha.le hb.le hc.le
    · intro u v w; dsimp [P]; ring
    · intro x y w hx hy hw; dsimp [P]; ring_nf; positivity
    · intro x y w hx hy hw; dsimp [P]; ring_nf; positivity
  rw [show k+z=1 by dsimp [z]; ring] at hp
  apply le_of_sub_nonneg
  rw [← mul_nonneg_iff_of_pos_right
    (show (0:ℝ) < (a*b+b*c+c*a)*(a+k*b)*(b+k*c)*(c+k*a) by positivity)]
  convert hp using 1
  dsimp [P]
  field_simp
  ring


theorem q12 (a b c : ℝ) (ha : 1≤a) (hb : 1≤b) (hc : 1≤c)
    (ua : a≤8/3) (ub : b≤8/3) (uc : c≤8/3) :
    a/b+b/c+c/a ≥ 2*a/(b+c)+2*b/(c+a)+2*c/(a+b) := by
  let P := fun a b c : ℝ =>
    (a^2*c+b^2*a+c^2*b)*(a+b)*(b+c)*(c+a) -
    2*a*b*c*(a*(c+a)*(a+b)+b*(a+b)*(b+c)+c*(b+c)*(c+a))
  have aux (u v w : ℝ) (hw : 1≤w) (hw1 : w≤u) (hw2 : w≤v) (hu : u≤8/3) :
      0 ≤ P u v w := by
    have hw0 : 0≤w := by linarith
    rcases le_total v u with h|h
    · let x := u-v
      let y := v-w
      have hx : 0≤x := by dsimp [x]; linarith
      have hy : 0≤y := by dsimp [y]; linarith
      have ht : 0 ≤ 5*w-3*(x+y) := by dsimp [x,y]; linarith
      have h1 : 0 ≤ (5*w-3*(x+y))*(x^3*y*w/3+8*x^2*y*w^2/9) := by positivity
      have h2 : 0 ≤ P (x+y+w) (y+w) w - (5*w-3*(x+y))*(x^3*y*w/3+8*x^2*y*w^2/9) := by
        dsimp [P]; ring_nf; positivity
      rw [show x+y+w=u by dsimp [x,y]; ring,show y+w=v by dsimp [y]; ring] at h2
      exact h1.trans (sub_nonneg.mp h2)
    · have h1 (x y : ℝ) (hx : 0≤x) (hy : 0≤y) : 0 ≤ P (y+w) (x+y+w) w := by
        dsimp [P]; ring_nf; positivity
      convert h1 (v-u) (u-w) (sub_nonneg.mpr h) (sub_nonneg.mpr hw1) using 2 <;> ring
  have hp : 0 ≤ P a b c := by
    rcases le_total c a with h|h
    · rcases le_total c b with j|j
      · exact aux a b c hc h j ua
      · convert aux c a b hb j (j.trans h) uc using 1; dsimp [P]; ring
    · rcases le_total a b with j|j
      · convert aux b c a ha j h ub using 1; dsimp [P]; ring
      · convert aux c a b hb (j.trans h) j uc using 1; dsimp [P]; ring
  have h1 : 0<a := by linarith
  have h2 : 0<b := by linarith
  have h3 : 0<c := by linarith
  apply le_of_sub_nonneg
  rw [← mul_nonneg_iff_of_pos_right (show (0:ℝ) < a*b*c*(a+b)*(b+c)*(c+a) by positivity)]
  convert hp using 1
  dsimp [P]
  field_simp
  ring

end V7B1

#print axioms V7B1.q3
#print axioms V7B1.q12
