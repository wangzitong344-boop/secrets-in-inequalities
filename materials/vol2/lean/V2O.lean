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
namespace V2O
theorem ex214 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : a*b*c*d=1) :
    2*(a-1)*(b-1)*(c-1)*(d-1) ≤ a^2+b^2+c^2+d^2-4 := by
  have H : 4 ≤ a+b+c+d := by
    have t : 0 ≤ (a+b)-(2*√(a*b)) := by
      nlinarith [Real.sq_sqrt (show 0 ≤ a*b by positivity), sq_nonneg (a-b),Real.sqrt_nonneg (a*b)]
    have u : 0 ≤ (c+d)-(2*√(c*d)) := by
      nlinarith [Real.sq_sqrt (show 0 ≤ c*d by positivity), sq_nonneg (c-d),Real.sqrt_nonneg (c*d)]
    have v : √(a*b)*√(c*d) = 1 := by rw [← Real.sqrt_mul (by positivity), ←mul_assoc,h,Real.sqrt_one]
    nlinarith [sq_nonneg (√(a*b)-√(c*d)),Real.sqrt_nonneg (a*b),Real.sqrt_nonneg (c*d)]
  have pair (x y u v : ℝ) (hx : 0<x) (hy : 0<y) (h₁ : x≤1) (h₂ : y≤1) :
      2*(x-1)*(y-1)*(u-1)*(v-1) ≤ (u-1)^2+(v-1)^2 := by
    have m := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
    have n : (1-x)*(1-y) ≤ 1 := by nlinarith
    linarith only [mul_nonneg m (sq_nonneg (u-v)),
      mul_le_mul_of_nonneg_right n (add_nonneg (sq_nonneg (u-1)) (sq_nonneg (v-1)))]
  have aux (x y u v : ℝ) (hx : 0<x) (hy : 0<y) (hu : 0<u) (hv : 0<v)
      (l : x≤1) (s : 4≤x+y+u+v) :
      2*(x-1)*(y-1)*(u-1)*(v-1) ≤ x^2+y^2+u^2+v^2-4 := by
    rcases le_total y 1 with p|p
    · linarith only [pair x y u v hx hy l p,s,sq_nonneg (x-1),sq_nonneg (y-1)]
    rcases le_total u 1 with q|q
    · linarith only [pair x u y v hx hu l q,s,sq_nonneg (x-1),sq_nonneg (u-1)]
    rcases le_total v 1 with r|r
    · linarith only [pair x v y u hx hv l r,s,sq_nonneg (x-1),sq_nonneg (v-1)]
    have m := mul_nonneg (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr p))
        (mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr r))
    linarith only [m,s,sq_nonneg (x-1),sq_nonneg (y-1),sq_nonneg (u-1),sq_nonneg (v-1)]
  rcases le_or_gt a 1 with x|x
  · exact aux a b c d ha hb hc hd x H
  rcases le_or_gt b 1 with y|y
  · linarith only [aux b c d a hb hc hd ha y (by linarith)]
  rcases le_or_gt c 1 with u|u
  · linarith only [aux c d a b hc hd ha hb u (by linarith)]
  rcases le_or_gt d 1 with v|v
  · linarith only [aux d a b c hd ha hb hc v (by linarith)]
  linarith [one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le x y.le) u.le) v.le]
end V2O

#print axioms V2O.ex214
