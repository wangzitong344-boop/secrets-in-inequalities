import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace Rev
private theorem same (x y z : ℝ) : 0≤x*y ∨ 0≤y*z ∨ 0≤z*x := by
  rcases le_total 0 x with h|h <;> rcases le_total 0 y with j|j <;>
    rcases le_total 0 z with i|i <;> first
      | exact Or.inl (mul_nonneg h j)
      | exact Or.inl (mul_nonneg_of_nonpos_of_nonpos h j)
      | exact Or.inr (Or.inl (mul_nonneg j i))
      | exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos j i))
      | exact Or.inr (Or.inr (mul_nonneg i h))
      | exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos i h))
private theorem aux542 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : 0≤(a+1/b-2)*(b+1/c-2)) :
    3 ≤ (a-1+1/b)*(b-1+1/c)+(b-1+1/c)*(c-1+1/a)+(c-1+1/a)*(a-1+1/b) := by
  have e : 2 ≤ b+1/b := by field_simp; apply (le_div_iff₀ (by positivity)).mpr; nlinarith [sq_nonneg (b-1)]
  have f : 4 ≤ (c+1/a)*(a+1/c) := by field_simp; apply (le_div_iff₀ (by positivity)).mpr; nlinarith [sq_nonneg (a*c-1)]
  linarith only [h, f, mul_le_mul_of_nonneg_left e (show 0 ≤ c+1/a by positivity)]
theorem ex542 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    3 ≤ (a-1+1/b)*(b-1+1/c)+(b-1+1/c)*(c-1+1/a)+(c-1+1/a)*(a-1+1/b) := by
  rcases same (a+1/b-2) (b+1/c-2) (c+1/a-2) with h|h|h
  · exact aux542 a b c ha hb hc h
  · linarith only [aux542 b c a hb hc ha h]
  · linarith only [aux542 c a b hc ha hb h]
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
private theorem aux546 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : 0≤(a-1)*(b-1)) : (a*b+b*c+c*a-a*b*c)^3 ≤ (1+a^3)*(1+b^3)*(1+c^3) := by
  have v : a*b+b*c+c*a-a*b*c ≤ c+a*b := by linarith only [mul_nonneg hc.le h]
  have w : (c+a*b)^3 ≤ (1+a^3)*(1+b^3)*(1+c^3) := by
    linarith only [amgm (a^3*c^3) (b^3*c^3) 1 (a*b*c^2) (by positivity) (by positivity)
      (by norm_num) (by ring),amgm (a^3) (b^3) (a^3*b^3*c^3) (a^2*b^2*c) (by positivity)
      (by positivity) (by positivity) (by ring)]
  rcases le_total 0 (a*b+b*c+c*a-a*b*c) with g|g
  · exact (pow_le_pow_left₀ g v 3).trans w
  · exact (show (a*b+b*c+c*a-a*b*c)^3 ≤ 0 from by
      rw [pow_succ];exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) g).trans (by positivity)
theorem ex546 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (a*b+b*c+c*a-a*b*c)^3 ≤ (1+a^3)*(1+b^3)*(1+c^3) := by
  rcases same (a-1) (b-1) (c-1) with h|h|h
  · exact aux546 a b c ha hb hc h
  · linarith only [aux546 b c a hb hc ha h]
  · linarith only [aux546 c a b hc ha hb h]
end Rev

#print axioms Rev.ex542
#print axioms Rev.ex546
