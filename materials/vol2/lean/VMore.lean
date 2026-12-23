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

private theorem amgm (x y z t : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (hp : x*y*z=t^3) : 3*t ≤ x+y+z := by
  have f : 0 ≤ (x+y+z)^3-27*x*y*z := by
    have h := add_nonneg (add_nonneg
      (mul_nonneg (show 0≤x+y+7*z by positivity) (sq_nonneg (x-y)))
      (mul_nonneg (show 0≤y+z+7*x by positivity) (sq_nonneg (y-z))))
      (mul_nonneg (show 0≤z+x+7*y by positivity) (sq_nonneg (z-x)))
    linarith only [h]
  by_contra! e
  have g := pow_lt_pow_left₀ e (by positivity) (show (3:ℕ)≠0 by decide)
  linarith only [g,f,hp]

theorem ex531 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a*b*c=1) :
    1 ≤ 1/(1+a)^2+1/(1+b)^2+1/(1+c)^2+1/(1+a+b+c) := by
  have e := amgm (a^2) (b^2) (c^2) 1 (by positivity) (by positivity) (by positivity)
    (by rw [← mul_pow,← mul_pow,h];ring)
  have f := amgm (a^2*b^2) (b^2*c^2) (c^2*a^2) 1 (by positivity) (by positivity) (by positivity)
    (by rw [show a^2*b^2*(b^2*c^2)*(c^2*a^2)=(a*b*c)^4 by ring,h];ring)
  have g := mul_le_mul_of_nonneg_right e (by positivity : 0≤a+b+c)
  have t := congrArg (fun x : ℝ => x*(a*b*c*(a+b+c)+2*(a+b+c)*(a*b+b*c+c*a)+4*(a+b+c)^2+9*(a+b+c)+6)) h
  dsimp only at t
  field_simp
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [g,f,t]
private def G (a b c : ℝ) :=
  (a+b+c)*(a*(a+b)*(b+c)^2+b*(c+a)^2*(b+c)+c*(a+b)^2*(c+a)-(a+b+c)*(a+b)*(b+c)*(c+a))+
    max (max ((a-b)^2) ((b-c)^2)) ((c-a)^2)*(a+b)*(b+c)*(c+a)
theorem ex518 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c)
    (hca : 0<c+a) (hs : a+b+c=1) :
    1-max (max ((a-b)^2) ((b-c)^2)) ((c-a)^2) ≤ a*(b+c)/(c+a)+b*(c+a)/(a+b)+c*(a+b)/(b+c) := by
  have g := cyclicGap G (by
    intro u v w; unfold G
    rw [max_assoc,max_comm ((u-v)^2)]; ring)
    (by
      intro x y z hx hy hz
      unfold G
      have L : (z-(x+y+z))^2 ≤ max (max ((x+y+z-(y+z))^2) ((y+z-z)^2)) ((z-(x+y+z))^2) := le_max_right _ _
      apply le_trans _ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right L (by positivity)) (by positivity)) (by positivity)))
      ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold G
      have L : (x+y+z-z)^2 ≤ max (max ((y+z-(x+y+z))^2) ((x+y+z-z)^2)) ((z-(y+z))^2) :=
        (le_max_right _ _).trans (le_max_left _ _)
      apply le_trans _ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right L (by positivity)) (by positivity)) (by positivity)))
      ring_nf; positivity)
    a b c ha hb hc
  unfold G at g
  rw [hs] at g
  field_simp
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [g]
theorem ex541 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    3/(a*b*c*(1+a*b*c)) ≤ 1/(a^3*(1+b^3))+1/(b^3*(1+c^3))+1/(c^3*(1+a^3)) := by
  have h := amgm ((1+a^3)/(a^3*(1+b^3))) ((1+b^3)/(b^3*(1+c^3))) ((1+c^3)/(c^3*(1+a^3)))
    (1/(a*b*c)) (by positivity) (by positivity) (by positivity) (by field_simp;ring)
  have g := amgm (a^3*(1+b^3)/(1+a^3)) (b^3*(1+c^3)/(1+b^3)) (c^3*(1+a^3)/(1+c^3))
    (a*b*c) (by positivity) (by positivity) (by positivity) (by field_simp;ring)
  have u (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
      (1+x^3)/(x^3*(1+y^3))+y^3*(1+z^3)/(1+y^3) = 1+(1+(x*y*z)^3)*(1/(x^3*(1+y^3))) := by
    field_simp; ring
  have u1 := u a b c ha hb hc
  have u2 := u b c a hb hc ha
  have u3 := u c a b hc ha hb
  rw [show b*c*a=a*b*c by ring] at u2
  rw [show c*a*b=a*b*c by ring] at u3
  have j : (1+(a*b*c)^3)*(3/(a*b*c*(1+a*b*c)))=3*(1/(a*b*c))+3*(a*b*c)-3 := by
    field_simp; ring
  apply le_of_mul_le_mul_left _ (show 0<1+(a*b*c)^3 by positivity)
  rw [j]
  linarith only [h,g,u1,u2,u3]
end Rev

#print axioms Rev.ex531
#print axioms Rev.ex518
#print axioms Rev.ex541
