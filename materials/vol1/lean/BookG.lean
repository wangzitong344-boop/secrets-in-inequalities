import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace BookG
open Finset
set_option maxHeartbeats 1000000

-- p.18 | 第2.1节推论1，正分母实数列的分式柯西不等式
theorem schwarz {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
    (∑ i, a i)^2 / (∑ i, b i) ≤ ∑ i, (a i)^2 / b i := by
  haveI : NeZero n := ⟨hn.ne'⟩
  have hpos : 0 < ∑ i, b i := sum_pos (fun i _ => hb i) univ_nonempty
  rw [div_le_iff₀ hpos]
  exact (div_le_iff₀ hpos).mp (Finset.sq_sum_div_le_sum_sq_div univ a (g := b) (fun i _ => hb i))

private lemma dot_le (a b c d : ℝ) :
    a*c+b*d ≤ Real.sqrt (a^2+b^2) * Real.sqrt (c^2+d^2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith only [sq_nonneg (a*d-b*c)]

-- p.18 | 第2.1节推论2，任意项数的平面三角不等式及修订后的等号充要条件
theorem plane_triangle {n : ℕ} (a b : Fin n → ℝ) :
    Real.sqrt ((∑ i, a i)^2+(∑ i, b i)^2) ≤ ∑ i, Real.sqrt ((a i)^2+(b i)^2) ∧
    (Real.sqrt ((∑ i, a i)^2+(∑ i, b i)^2) = ∑ i, Real.sqrt ((a i)^2+(b i)^2) ↔
      ∀ i j, a i*a j+b i*b j =
        Real.sqrt ((a i)^2+(b i)^2) * Real.sqrt ((a j)^2+(b j)^2)) := by
  let R := fun i => Real.sqrt ((a i)^2+(b i)^2)
  have hR : 0 ≤ ∑ i, R i := sum_nonneg (fun i _ => Real.sqrt_nonneg _)
  have hgap (i j) : 0 ≤ R i * R j - (a i*a j+b i*b j) :=
    sub_nonneg.mpr (dot_le _ _ _ _)
  have hid : (∑ i, R i)^2 - ((∑ i, a i)^2+(∑ i, b i)^2) =
      ∑ i, ∑ j, (R i * R j - (a i*a j+b i*b j)) := by
    simp only [sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hle : Real.sqrt ((∑ i, a i)^2+(∑ i, b i)^2) ≤ ∑ i, R i := by
    apply le_of_sq_le_sq _ hR
    rw [Real.sq_sqrt (by positivity), ← sub_nonneg, hid]
    exact sum_nonneg (fun i _ => sum_nonneg (fun j _ => hgap i j))
  refine ⟨hle, ?_⟩
  have he : Real.sqrt ((∑ i, a i)^2+(∑ i, b i)^2) = ∑ i, R i ↔
      (∑ i, R i)^2 - ((∑ i, a i)^2+(∑ i, b i)^2) = 0 := by
    constructor
    · intro h
      rw [← h, Real.sq_sqrt (by positivity), sub_self]
    · intro h
      apply le_antisymm hle
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by positivity)]
      exact (sub_eq_zero.mp h).le
  rw [hid] at he
  simp only [sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ => hgap i j)),
    sum_eq_zero_iff_of_nonneg (fun i _ => hgap _ i), mem_univ, forall_true_left,
    sub_eq_zero] at he
  exact he.trans ⟨fun h i j => (h i j).symm, fun h i j => (h i j).symm⟩

-- p.19 | 第2.1节推论3，实数列和的平方上界
theorem square_sum {n : ℕ} (a : Fin n → ℝ) :
    (∑ i, a i)^2 ≤ (n : ℝ) * ∑ i, (a i)^2 := by
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℝ)) a)

private lemma sqs_pos {a b : ℝ} (h : 0 < a+b) : 0 < a^2+b^2 := by
  linarith only [sq_nonneg (a-b), sq_pos_of_pos h]

private lemma recip_tangent (s q : ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    2*u*s*q-u*v*s^2 ≤ (u/v)*q^2 := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hv]
  linarith only [mul_nonneg hu (sq_nonneg (q-v*s))]

private lemma three_weighted {a b c x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hq : 0 < a*x+b*y+c*z) :
    (a+b+c)^2/(a*x+b*y+c*z) ≤ a/x+b/y+c/z := by
  rw [div_le_iff₀ hq]
  apply le_of_mul_le_mul_right _ hq
  linarith only [recip_tangent (a+b+c) (a*x+b*y+c*z) ha hx,
    recip_tangent (a+b+c) (a*x+b*y+c*z) hb hy, recip_tangent (a+b+c) (a*x+b*y+c*z) hc hz]

private lemma ex16_compare {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a+b) (hbc : 0 < b+c) (hca : 0 < c+a)
    (hq : 0 < a*(b^2+c^2)+b*(c^2+a^2)+c*(a^2+b^2)) :
    4/5*(1/(b+c)+1/(c+a)+1/(a+b)) ≤
      (a+b+c)^2/(a*(b^2+c^2)+b*(c^2+a^2)+c*(a^2+b^2)) := by
  have hsum : 1/(b+c)+1/(c+a)+1/(a+b) =
      ((c+a)*(a+b)+(a+b)*(b+c)+(b+c)*(c+a))/((b+c)*(c+a)*(a+b)) := by
    field_simp
    ring
  rw [hsum, div_mul_div_comm, div_le_div_iff₀ (by positivity) hq]
  linarith only [show 0 ≤ a*b*(a+b)*(a-b)^2 by positivity,
    show 0 ≤ b*c*(b+c)*(b-c)^2 by positivity, show 0 ≤ c*a*(c+a)*(c-a)^2 by positivity,
    show 0 ≤ a*b*c*(a^2+b^2+c^2+3*(a*b+b*c+c*a)) by positivity]

-- p.26–27 | 例2.1.16 完整结论，三数非负且至多一个零
theorem ex16 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a+b) (hbc : 0 < b+c) (hca : 0 < c+a) :
    4/5*(1/(b+c)+1/(c+a)+1/(a+b)) ≤ a/(b^2+c^2)+b/(c^2+a^2)+c/(a^2+b^2) := by
  have hx := sqs_pos hbc
  have hy := sqs_pos hca
  have hz := sqs_pos hab
  have hq : 0 < a*(b^2+c^2)+b*(c^2+a^2)+c*(a^2+b^2) := by
    rcases ha.eq_or_lt with h|h
    · have hb' : 0 < b := by linarith
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos hb' hy)) (mul_nonneg hc hz.le)
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)) (mul_nonneg hc hz.le)
  exact (ex16_compare ha hb hc hab hbc hca hq).trans (three_weighted ha hb hc hx hy hz hq)

private lemma gm_le {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    (∏ i, a i)^(1/(n:ℝ)) ≤ (∑ i, a i)/n := by
  have hw : 0 < ∑ _i : Fin n, (1:ℝ) := by simp [hn]
  simpa [one_div] using Real.geom_mean_le_arith_mean univ (fun _ : Fin n => (1:ℝ)) a
    (fun i _ => zero_le_one) hw (fun i _ => (ha i).le)

-- p.28 | 第2.2节推论2，任意正整数 n 的乘积不等式
theorem product_one_add {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) :
    (1+(∏ i, a i)^(1/(n:ℝ)))^n ≤ ∏ i, (1+a i) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hu (i) : 0 < 1+a i := add_pos zero_lt_one (ha i)
  have hp : 0 < ∏ i, (1+a i) := prod_pos (fun i _ => hu i)
  have hr : 0 < ∏ i, a i := prod_pos (fun i _ => ha i)
  have h₁ := gm_le hn (fun i => 1/(1+a i)) (fun i => div_pos zero_lt_one (hu i))
  have h₂ := gm_le hn (fun i => a i/(1+a i)) (fun i => div_pos (ha i) (hu i))
  have h := add_le_add h₁ h₂
  rw [← add_div, ← sum_add_distrib] at h
  have he (i) : 1/(1+a i) + a i/(1+a i)=1 := by rw [← add_div, div_self (hu i).ne']
  simp only [prod_div_distrib, prod_const_one, he, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, div_self hn'.ne'] at h
  rw [Real.div_rpow zero_le_one hp.le, Real.one_rpow, Real.div_rpow hr.le hp.le,
    ← add_div, div_le_iff₀ (Real.rpow_pos_of_pos hp _), one_mul] at h
  have g := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.rpow_nonneg hr.le _)) h n
  rw [← Real.rpow_mul_natCast hp.le, one_div, inv_mul_cancel₀ hn'.ne', Real.rpow_one] at g
  simpa only [one_div] using g

end BookG

-- 对每项公开声明检查全部传递公理依赖。

#print axioms BookG.schwarz
#print axioms BookG.plane_triangle
#print axioms BookG.square_sum
#print axioms BookG.ex16
#print axioms BookG.product_one_add
