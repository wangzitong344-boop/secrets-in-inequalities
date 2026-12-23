import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

namespace BookD
open Finset
set_option maxHeartbeats 1200000

-- p.25 | 例2.1.14 原题的严格反例 a=b=c=d=r=2
theorem original_false : ∃ a b c d r : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    1 ≤ r ∧ r^4 = a*b*c*d ∧ (a*b+1)/(a+1) + (b*c+1)/(b+c) +
    (c*d+1)/(c+1) + (d*a+1)/(d+1) < 4*(1+r^2)/(1+r) := by
  refine ⟨2,2,2,2,2,?_⟩
  norm_num

-- p.25 | 例2.1.14 只纠正分母仍然不成立
theorem denominator_only_false : ∃ a b c d r : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    0 < r ∧ r < 1 ∧ r^4 = a*b*c*d ∧ (a*b+1)/(a+1) + (b*c+1)/(b+1) +
    (c*d+1)/(c+1) + (d*a+1)/(d+1) < 4*(1+r^2)/(1+r) := by
  refine ⟨1,1/4,1,1/4,1/2,?_⟩
  norm_num

-- p.26 | 例2.1.14 用于估计 A 的二项倒数和
theorem pair_bound (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    4/(u+v) ≤ 1/u + 1/v := by
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (u-v)]

-- p.26 | 例2.1.14 交叉组合的下界
theorem pair_sum (X Y r : ℝ) (hx : 0 < X) (hy : 0 < Y) (hr : 1 ≤ r) :
    8/(1+r) ≤ 4*X/(X+r*Y)+4*Y/(Y+r*X) := by
  have hr0 : 0 < r := by linarith
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (mul_nonneg hr0.le (sub_nonneg.mpr hr)) (sq_nonneg (X-Y))]

-- p.26 | 例2.1.14 Cauchy 估计的单项配方
theorem tan_bound (z u k : ℝ) (hz : 0 < z) (hu : 0 < u) :
    2*k*z ≤ z/u + k^2*(z*u) := by
  field_simp
  rw [le_div_iff₀ hu]
  nlinarith only [mul_nonneg hz.le (sq_nonneg (1-k*u))]

-- p.26 | 例2.1.14 估计 B 所需的四元不等式
theorem bound_B (x y z t r : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 < t) (hr : 1 ≤ r) :
    4/(1+r) ≤ z/(r*y+x) + t/(r*z+y) + x/(r*t+z) + y/(r*x+t) := by
  have hr0 : 0 < r := by linarith
  let S := x+y+z+t
  let k := 4/((1+r)*S)
  let W := z*(r*y+x)+t*(r*z+y)+x*(r*t+z)+y*(r*x+t)
  have hS : 0 < S := by unfold S; positivity
  have hw : W ≤ (1+r)*S^2/4 := by
    unfold W S
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (x+z-y-t)),
      sq_nonneg (x-z), sq_nonneg (y-t)]
  have hk : k^2*((1+r)*S^2/4) = 4/(1+r) := by unfold k; field_simp; ring
  have hk' : 2*k*S = 8/(1+r) := by unfold k; field_simp; ring
  have hw' := mul_le_mul_of_nonneg_left hw (sq_nonneg k)
  rw [hk] at hw'
  unfold W at hw'
  have h1 := tan_bound z (r*y+x) k hz (by positivity)
  have h2 := tan_bound t (r*z+y) k ht (by positivity)
  have h3 := tan_bound x (r*t+z) k hx (by positivity)
  have h4 := tan_bound y (r*x+t) k hy (by positivity)
  unfold S at hk'
  simp only [div_eq_mul_inv] at hk' hw' h1 h2 h3 h4 ⊢
  linarith only [hw',hk',h1,h2,h3,h4]

-- p.26 | 例2.1.14 估计 A 并合并 B
theorem ratio_bound (x y z t r : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 < t) (hr : 1 ≤ r) :
    4*(1+r^2)/(1+r) ≤ (r^2*z+x)/(r*y+x)+(r^2*t+y)/(r*z+y)+
      (r^2*x+z)/(r*t+z)+(r^2*y+t)/(r*x+t) := by
  have hr0 : 0 < r := by linarith
  have h1 := mul_le_mul_of_nonneg_left (pair_bound (r*y+x) (r*t+z)
    (by positivity) (by positivity)) (show 0 ≤ x+z by positivity)
  have h2 := mul_le_mul_of_nonneg_left (pair_bound (r*z+y) (r*x+t)
    (by positivity) (by positivity)) (show 0 ≤ y+t by positivity)
  rw [show r*y+x+(r*t+z) = x+z+r*(y+t) by ring] at h1
  rw [show r*z+y+(r*x+t) = y+t+r*(x+z) by ring] at h2
  have h3 := pair_sum (x+z) (y+t) r (by positivity) (by positivity) hr
  have h4 := mul_le_mul_of_nonneg_left (bound_B x y z t r hx hy hz ht hr)
    (show 0 ≤ r^2-1 by nlinarith)
  simp only [div_eq_mul_inv] at h1 h2 h3 h4 ⊢
  linarith only [h1,h2,h3,h4]

-- p.25 | 例2.1.14 修订题面完整证明，第二分母为 b+1 且 r 至少为 1
theorem corrected (a b c d r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hr : 1 ≤ r) (hp : r^4 = a*b*c*d) :
    4*(1+r^2)/(1+r) ≤ (a*b+1)/(a+1)+(b*c+1)/(b+1)+(c*d+1)/(c+1)+(d*a+1)/(d+1) := by
  have hr0 : 0 < r := by linarith
  have h := ratio_bound (r^3) (a*r^2) (a*b*r) (a*b*c) r
    (by positivity) (by positivity) (by positivity) (by positivity) hr
  have aux (x y z u v : ℝ) (hx : 0 < x) (hu : 0 < u)
      (e : r*y = u*x) (f : r*z = v*y) : (r^2*z+x)/(r*y+x) = (u*v+1)/(u+1) := by
    rw [show r^2*z = u*v*x by linear_combination v*e + r*f, e]
    have hux : 0 < u*x+x := by positivity
    field_simp
    ring
  have e1 : r*(a*r^2) = a*r^3 := by ring
  have e2 : r*(a*b*r) = b*(a*r^2) := by ring
  have e3 : r*(a*b*c) = c*(a*b*r) := by ring
  have e4 : r*r^3 = d*(a*b*c) := by linear_combination hp
  rw [aux _ _ _ _ _ (by positivity) ha e1 e2, aux _ _ _ _ _ (by positivity) hb e2 e3,
      aux _ _ _ _ _ (by positivity) hc e3 e4, aux _ _ _ _ _ (by positivity) hd e4 e1] at h
  exact h

-- p.26 | 例2.1.14 修订后 r=1 时还有一族等号
theorem extra_equality (u : ℝ) (hu : 0 < u) :
    u*u⁻¹*u*u⁻¹ = 1 ∧
    (u*u⁻¹+1)/(u+1)+(u⁻¹*u+1)/(u⁻¹+1)+(u*u⁻¹+1)/(u+1)+(u⁻¹*u+1)/(u⁻¹+1)=4 := by
  constructor
  · field_simp
  · field_simp
    ring
end BookD

-- 对每项公开声明检查全部传递公理依赖。

#print axioms BookD.original_false
#print axioms BookD.denominator_only_false
#print axioms BookD.pair_bound
#print axioms BookD.pair_sum
#print axioms BookD.tan_bound
#print axioms BookD.bound_B
#print axioms BookD.ratio_bound
#print axioms BookD.corrected
#print axioms BookD.extra_equality
