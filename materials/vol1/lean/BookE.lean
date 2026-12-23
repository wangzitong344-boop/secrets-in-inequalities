import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

namespace BookE
open Finset
set_option maxHeartbeats 1000000

-- p.5 | 案例2 加权 AM–GM，允许零权重，并给出等号条件
theorem weighted {n : ℕ} (a w : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1) :
    (∏ i, a i ^ w i) ≤ ∑ i, w i * a i ∧
    ((∏ i, a i ^ w i) = ∑ i, w i * a i ↔ ∀ j, w j ≠ 0 → a j = ∑ i, w i*a i) := by
  constructor
  · exact Real.geom_mean_le_arith_mean_weighted univ w a (fun i _ => hw i) h (fun i _ => (ha i).le)
  · simpa using Real.geom_mean_eq_arith_mean_weighted_iff univ w a
      (fun i _ => hw i) h (fun i _ => (ha i).le)

-- p.3 | 定理1 正实数 AM–GM 与等号，等号条件写成每项都等于算术平均
theorem amgm {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    (∏ i, a i) ^ (1 / (n : ℝ)) ≤ (∑ i, a i) / n ∧
    ((∏ i, a i) ^ (1 / (n : ℝ)) = (∑ i, a i) / n ↔ ∀ j, a j = (∑ i, a i) / n) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hw : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by simp [hn'.ne']
  have h := weighted a (fun _ => (1 / (n : ℝ))) ha (fun _ => by positivity) hw
  rw [Real.finset_prod_rpow univ a (fun i _ => (ha i).le), ← Finset.mul_sum] at h
  simpa only [div_eq_mul_inv, one_mul, mul_one, ne_eq, inv_eq_zero, hn'.ne', not_false_eq_true, true_implies, mul_comm] using h

-- p.18 | 定理2 第二证的完整双和恒等式，第22页同用
theorem lagrange {n : ℕ} (a b : Fin n → ℝ) :
    (∑ i, a i ^ 2) * (∑ j, b j ^ 2) - (∑ i, a i * b i)^2 =
    (∑ i, ∑ j, (a i * b j - a j * b i)^2) / 2 := by
  have h (i j : Fin n) : (a i * b j - a j * b i)^2 =
      a i^2*b j^2 + b i^2*a j^2 - (2*(a i*b i))*(a j*b j) := by ring
  simp only [h, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

-- p.17 | 定理2 全体实向量的 Cauchy–Schwarz 不等式
theorem cs {n : ℕ} (a b : Fin n → ℝ) :
    (∑ i, a i * b i)^2 ≤ (∑ i, a i ^ 2) * (∑ j, b j ^ 2) := by
  rw [← sub_nonneg,lagrange]
  exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _) (by norm_num)

-- p.17 | 定理2 修订后的充要等号条件，含零向量
theorem cs_eq {n : ℕ} (a b : Fin n → ℝ) :
    (∑ i, a i ^ 2) * (∑ j, b j ^ 2) = (∑ i, a i * b i)^2 ↔
    (∀ j, b j = 0) ∨ ∃ k : ℝ, ∀ i, a i = k * b i := by
  rw [← sub_eq_zero, lagrange, div_eq_zero_iff]
  simp only [OfNat.ofNat_ne_zero, or_false, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (a i * b j - a j * b i))),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _), mem_univ, forall_true_left,
    sq_eq_zero_iff, sub_eq_zero]
  constructor
  · intro h
    by_cases hb : ∀ j, b j = 0
    · exact Or.inl hb
    · push_neg at hb
      obtain ⟨j,hj⟩ := hb
      refine Or.inr ⟨a j/b j, fun i => ?_⟩
      rw [div_mul_eq_mul_div,eq_div_iff hj]
      exact h i j
  · rintro (hb|⟨k,hk⟩) i j
    · simp [hb]
    · rw [hk i,hk j]; ring

-- p.27 | 定理3 一般正矩阵 Hölder 不等式
theorem holder {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Fin m → Fin n → ℝ)
    (ha : ∀ i j, 0 < A i j) :
    (∑ j, (∏ i, A i j) ^ (1 / (m : ℝ))) ^ m ≤ ∏ i, ∑ j, A i j := by
  let S := fun i => ∑ j, A i j
  haveI : NeZero n := ⟨hn.ne'⟩
  have hs (i) : 0 < S i := sum_pos (fun j _ => ha i j) univ_nonempty
  have hp : 0 < ∏ i, S i := prod_pos (fun i _ => hs i)
  have hm' : 0 < (m : ℝ) := by positivity
  have key (j : Fin n) := (amgm hm (fun i => A i j / S i) (fun i => div_pos (ha i j) (hs i))).1
  have hh := Finset.sum_le_sum (s := univ) (fun j _ => key j)
  simp only [prod_div_distrib] at hh
  have numer (j : Fin n) : 0 ≤ ∏ i, A i j := (prod_pos (fun i _ => ha i j)).le
  have normrow (i : Fin m) : ∑ j, A i j / S i = 1 := by
    rw [← Finset.sum_div]
    exact div_self (hs i).ne'
  simp only [fun j => Real.div_rpow (numer j) hp.le, ← Finset.sum_div] at hh
  rw [Finset.sum_comm] at hh
  simp only [normrow, sum_const,card_univ, Fintype.card_fin,nsmul_eq_mul,mul_one,
      div_self hm'.ne',div_le_iff₀ (Real.rpow_pos_of_pos hp (1/(m:ℝ))), one_mul] at hh
  have h0 : 0 ≤ ∑ j, (∏ i, A i j) ^ (1 / (m : ℝ)) :=
    sum_nonneg fun j _ => Real.rpow_nonneg (numer j) _
  have hpow := pow_le_pow_left₀ h0 hh m
  rw [← Real.rpow_mul_natCast hp.le, one_div, inv_mul_cancel₀ hm'.ne', Real.rpow_one] at hpow
  simpa only [one_div] using hpow

-- p.46 | 定理7 加权 Jensen 的一般形式
theorem jensen {n : ℕ} {a b : ℝ} (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Icc a b) f)
    (x w : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Icc a b)
    (hw : ∀ i, 0 ≤ w i) (h : ∑ i, w i = 1) :
    f (∑ i, w i*x i) ≤ ∑ i, w i*f (x i) := by
  simpa only [smul_eq_mul] using hf.map_sum_le (t := univ) (w := w) (p := x)
    (fun i _ => hw i) h (fun i _ => hx i)

-- p.45 | 定理6 等权 Jensen
theorem equal_jensen {n : ℕ} (hn : 0 < n) {a b : ℝ} (f : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Icc a b) f) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Icc a b) :
    (n : ℝ)*f ((∑ i, x i)/n) ≤ ∑ i, f (x i) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have h := jensen f hf x (fun _ => 1/(n : ℝ)) hx (fun _ => by positivity) (by simp [hn'.ne'])
  rw [← Finset.mul_sum, ← Finset.mul_sum, one_div, inv_mul_eq_div, inv_mul_eq_div,
      le_div_iff₀ hn',mul_comm] at h
  exact h

-- p.46 | 例4.1.1 反例，正数乘积为 1 故正三次根为 1
theorem jensen_example_false :
    ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x*y*z = 1 ∧
    3/(1+(x*y*z)^((1:ℝ)/3)) < 1/(1+x)+1/(1+y)+1/(1+z) := by
  refine ⟨1/2,1/2,4,?_⟩
  norm_num [Real.one_rpow]
end BookE

-- 对每项公开声明检查全部传递公理依赖。

#print axioms BookE.weighted
#print axioms BookE.amgm
#print axioms BookE.lagrange
#print axioms BookE.cs
#print axioms BookE.cs_eq
#print axioms BookE.holder
#print axioms BookE.jensen
#print axioms BookE.equal_jensen
#print axioms BookE.jensen_example_false
