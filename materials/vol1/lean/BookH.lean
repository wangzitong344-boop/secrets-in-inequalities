import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

namespace BookH
-- p.46 | 例4.1.1 二元化简的符号
theorem direction (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2/(1+a*b) - (1/(1+a^2) + 1/(1+b^2)) =
      (a-b)^2 * (1-a*b) / ((1+a^2)*(1+b^2)*(1+a*b)) := by
  field_simp
  ring

-- p.46 | 例4.1.1 书中所用二元式在两个参数都至少为一时也有反例
theorem binary_counter :
    2/((1:ℝ)+2*1) < 1/(1+(2:ℝ)^2)+1/(1+(1:ℝ)^2) := by norm_num

-- p.46 | 例4.1.1 另一组原题反例，正数乘积大于 1
theorem strict_product :
    ∃ x y : ℝ, 1 ≤ x ∧ 1 ≤ y ∧ 1 < x*y ∧
      2/(1+(x*y)^((1:ℝ)/2)) < 1/(1+x)+1/(1+y) := by
  refine ⟨4,1,by norm_num,by norm_num,by norm_num,?_⟩
  rw [mul_one,← Real.sqrt_eq_rpow, show Real.sqrt 4 = 2 by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num]
  norm_num

-- p.46 | 推论（1） 若只换结论的均值，取 f(x) = -x 即失败
theorem means_change :
    (∀ x y : ℝ, -x + -y ≥ 2 * (-((x+y)/2))) ∧
    (-(1:ℝ) + -(4:ℝ) < 2 * (-Real.sqrt (1 * 4))) := by
  constructor
  · intro x y; linarith
  · have h : Real.sqrt 4 = 2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
    rw [one_mul,h]
    norm_num

-- p.17 | 定理2 原等号条件反例，a=(1,0)，b=(0,0)
theorem zero_case : ((1:ℝ)^2+0^2)*(0^2+0^2) = (1*0+0*0)^2 ∧
    ¬ ∃ k : ℝ, 1=k*0 ∧ 0=k*0 := by norm_num
end BookH

-- 对每项公开声明检查全部传递公理依赖。

#print axioms BookH.direction
#print axioms BookH.binary_counter
#print axioms BookH.strict_product
#print axioms BookH.means_change
#print axioms BookH.zero_case
