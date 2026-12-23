import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

namespace BookF
open Finset
set_option maxHeartbeats 1200000
noncomputable section

-- p.8 | 例1.1.8 令题中项数为 n+1，n 至少为 1
theorem ex08 {n : ℕ} (hn : 0 < n) (x : Fin (n+1) → ℝ) (hx : ∀ i, 0 < x i)
    (h : ∑ i, 1/(1+x i) = 1) : (n : ℝ)^(n+1) ≤ ∏ i, x i := by
  let f := fun i => 1 / (1+x i)
  have hf (i) : 0 < f i := by unfold f; have := hx i; positivity
  have hsum : ∑ i, f i = 1 := h
  have hn' : 0 < (n : ℝ) := by positivity
  let g := fun i => ∏ j ∈ univ.erase i, f j
  have hg (i) : 0 < g i := prod_pos (fun j _ => hf j)
  have h1 (i : Fin (n+1)) : (n : ℝ) * (g i)^((n : ℝ)⁻¹) ≤ x i * f i := by
    have hc : (univ.erase i).card = n := by simp
    have hw : ∑ _j ∈ univ.erase i, (n : ℝ)⁻¹ = 1 := by simp [hc,hn'.ne']
    have hi := Real.geom_mean_le_arith_mean_weighted (univ.erase i) (fun _ => (n : ℝ)⁻¹)
      f (fun _ _ => by positivity) hw (fun j _ => (hf j).le)
    rw [Real.finset_prod_rpow _ f (fun j _ => (hf j).le), ← Finset.mul_sum,
        inv_mul_eq_div, le_div_iff₀ hn',mul_comm] at hi
    have hsub := Finset.sum_erase_add univ f (mem_univ i)
    rw [hsum] at hsub
    have ht : (1+x i)*f i = 1 := by unfold f; have := hx i; field_simp
    exact hi.trans (by linarith only [ht,hsub])
  have h2 := Finset.prod_le_prod (s := univ)
    (fun i _ => mul_nonneg hn'.le (Real.rpow_nonneg (hg i).le _)) (fun i _ => h1 i)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    Real.finset_prod_rpow _ g (fun i _ => (hg i).le),prod_mul_distrib] at h2
  have hpos : 0 < ∏ i, f i := prod_pos (fun i _ => hf i)
  have hprod : ∏ i, g i = (∏ j, f j)^n := by
    apply mul_right_cancel₀ hpos.ne'
    rw [← prod_mul_distrib,← pow_succ]
    calc
      _ = ∏ _i : Fin (n+1), ∏ j, f j := prod_congr rfl fun i _ => prod_erase_mul univ f (mem_univ i)
      _ = _ := by simp
  rw [hprod,← Real.rpow_natCast_mul hpos.le, mul_inv_cancel₀ hn'.ne',Real.rpow_one] at h2
  exact le_of_mul_le_mul_right h2 hpos

-- 以下以 a 1 到 a n 表示本书下标，a 0 从不使用。
def pref (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, a (i+1)
def avg (a : ℕ → ℝ) (n : ℕ) : ℝ := 2*pref a n/((n:ℝ)*(n+1))

private lemma avg_times (a : ℕ → ℝ) (n : ℕ) :
    (n:ℝ)*(n+1)*avg a n = 2*pref a n := by
  cases n with
  | zero => simp [pref]
  | succ n => unfold avg; field_simp

private lemma avg_bounds (a : ℕ → ℝ) (n : ℕ)
    (ha : ∀ i, i < n → 0 < a (i+1) ∧ a (i+1) ≤ (i:ℝ)+1) :
    0 ≤ avg a n ∧ avg a n ≤ 1 := by
  have h : 0 ≤ pref a n := sum_nonneg fun i hi => (ha i (mem_range.mp hi)).1.le
  constructor
  · unfold avg; positivity
  have h' : 2*pref a n ≤ (n:ℝ)*(n+1) := by
    induction n with
    | zero => simp [pref]
    | succ n ih =>
      have hi := ih (fun i h => ha i (by omega))
        (sum_nonneg fun i h => (ha i (by simp at h; omega)).1.le)
      unfold pref at hi ⊢
      rw [sum_range_succ,Nat.cast_succ]
      linarith [(ha n (by omega)).2]
  by_cases hn : n = 0
  · simp [avg,hn]
  exact (div_le_one (by positivity : 0 < (n:ℝ)*(n+1))).mpr h'

private lemma avg_step (a : ℕ → ℝ) (n : ℕ) (hu : 0 ≤ avg a n) (hx : 0 < a (n+1)) :
    ((n:ℝ)+2) * (avg a n ^ n * a (n+1)^2) ≤
    ((n:ℝ)+1) * (2 * pref a (n+1) * avg a (n+1)^(n+1)) := by
  let x := a (n+1) / ((n:ℝ)+1)
  have hx0 : 0 ≤ x := by unfold x; positivity
  have h := Real.geom_mean_le_arith_mean2_weighted
    (show 0 ≤ (n:ℝ)/(n+2) by positivity) (show 0 ≤ (2:ℝ)/(n+2) by positivity)
    hu hx0 (by field_simp)
  have e : (n:ℝ)/(n+2)*avg a n + 2/((n:ℝ)+2)*x = avg a (n+1) := by
    have e1 := avg_times a (n+1)
    have e0 := avg_times a n
    rw [Nat.cast_succ] at e1
    have e2 : pref a (n+1) = pref a n + a (n+1) := sum_range_succ _ _
    rw [e2] at e1
    unfold x
    field_simp
    linear_combination ((n:ℝ)+2)*e0 - ((n:ℝ)+2)*e1
  rw [e] at h
  have hpow := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hu _) (Real.rpow_nonneg hx0 _)) h (n+2)
  rw [mul_pow, ← Real.rpow_mul_natCast hu, ← Real.rpow_mul_natCast hx0, Nat.cast_add,
      Nat.cast_ofNat, div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity),
      Real.rpow_natCast, Real.rpow_two] at hpow
  rw [← avg_times, Nat.cast_succ]
  unfold x at hpow
  rw [div_pow,← mul_div_assoc, div_le_iff₀ (by positivity)] at hpow
  rw [pow_succ (avg a (n+1)) (n+1)] at hpow
  ring_nf at hpow ⊢
  nlinarith only [mul_le_mul_of_nonneg_left hpow (show 0 ≤ (n:ℝ)+2 by positivity)]

private lemma stronger (a : ℕ → ℝ) (n : ℕ)
    (ha : ∀ i, i < n → 0 < a (i+1) ∧ a (i+1) ≤ (i:ℝ)+1) :
    ((n:ℝ)+1)*(∏ i ∈ range n, a (i+1)^2) ≤
      (2^n * ∏ i ∈ range n, pref a (i+1)) * avg a n^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : ∀ i, i < n → 0 < a (i+1) ∧ a (i+1) ≤ (i:ℝ)+1 :=
      fun i hi => ha i (by omega)
    have h1 := ih hprev
    have h2 := avg_step a n (avg_bounds a n hprev).1 (ha n (by omega)).1
    have h3 : 0 ≤ (2:ℝ)^n * ∏ i ∈ range n, pref a (i+1) := by
      refine mul_nonneg (by positivity) (prod_nonneg ?_)
      intro i hi
      simp at hi
      exact sum_nonneg fun j hj => (ha j (by simp at hj; omega)).1.le
    rw [prod_range_succ,prod_range_succ,Nat.cast_succ,pow_succ (2:ℝ)]
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
    linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ ((n:ℝ)+2)*a (n+1)^2 by positivity),
      mul_le_mul_of_nonneg_left h2 h3]

-- p.7 | 例1.1.6 一般 n 的前缀积不等式，按归纳法证明更强的带余因子版本
theorem ex06 (a : ℕ → ℝ) (n : ℕ)
    (ha : ∀ i, i < n → 0 < a (i+1) ∧ a (i+1) ≤ (i:ℝ)+1) :
    ((n:ℝ)+1)*(∏ i ∈ range n, a (i+1)^2) ≤
    2^n * ∏ i ∈ range n, (∑ j ∈ range (i+1), a (j+1)) := by
  have hpos : 0 ≤ (2:ℝ)^n * ∏ i ∈ range n, pref a (i+1) := by
    refine mul_nonneg (by positivity) (prod_nonneg ?_)
    intro i hi
    simp at hi
    exact sum_nonneg fun j hj => (ha j (by simp at hj; omega)).1.le
  exact (stronger a n ha).trans (mul_le_of_le_one_right hpos
    (pow_le_one₀ (avg_bounds a n ha).1 (avg_bounds a n ha).2))
end
end BookF

-- 对每项公开声明检查全部传递公理依赖。

#print axioms BookF.ex08
#print axioms BookF.ex06
