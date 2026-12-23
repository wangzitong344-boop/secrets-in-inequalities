import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 3000000
namespace ExtraB12
-- p.21 | 例 2.1.5 的任意有限项推广
theorem ex215_general {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h : ∃ i j, i ≠ j ∧ 0 < a i ∧ 0 < a j) :
    4/(∑ i, a i) ≤ ∑ i, a i / ((∑ k, a k^2) - a i^2) := by
  classical
  obtain ⟨i,j,hij,hi,hj⟩ := h
  let S := ∑ k, a k^2
  let H := ∑ k, a k
  have hh : 0 < H := hi.trans_le (single_le_sum (f := a) (fun k _ => ha k) (mem_univ i))
  have hB (k : ι) : 0 < S - a k^2 := by
    obtain ⟨l,hl,hkl⟩ : ∃ l, 0 < a l ∧ l ≠ k := by
      by_cases hk : i = k
      · exact ⟨j,hj,hk ▸ hij.symm⟩
      · exact ⟨i,hi,hk⟩
    have h1 := single_le_sum (s := univ.erase k) (f := fun x => a x ^ 2)
      (fun x _ => sq_nonneg _) (mem_erase.mpr ⟨hkl,mem_univ _⟩)
    unfold S
    rw [← Finset.sum_erase_eq_sub (mem_univ k)]
    exact (sq_pos_of_pos hl).trans_le h1
  have hs : 0 < S := by linarith only [hB i,sq_nonneg (a i)]
  have aux (k : ι) :
      8*H*S*a k^2-4*S^2*a k ≤ H^2*S^2*(a k/(S-a k^2)) := by
    rw [← mul_div_assoc,le_div_iff₀ (hB k)]
    linarith only [mul_nonneg (ha k) (add_nonneg (sq_nonneg (H*S-4*a k*(S-a k^2)))
      (mul_nonneg (show 0 ≤ 4*(S-a k^2) from mul_nonneg (by norm_num) (hB k).le)
        (sq_nonneg (S-2*a k^2))))]
  have hk := sum_le_sum (s := univ) (fun k _ => aux k)
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at hk
  change 8*H*S*S-4*S^2*H ≤ H^2*S^2*_ at hk
  rw [div_le_iff₀ hh]
  apply le_of_mul_le_mul_left _ (show 0 < H*S^2 by positivity)
  change H*S^2*4 ≤ H*S^2*(_*H)
  linarith only [hk]

-- p.11 | 例 1.1.15 的五元估计
theorem ex15_step (a b c d e : ℝ) :
    a*e+b*e+c*e+d*e ≤ a^2+b^2+c^2+d^2+e^2 := by
  linarith only [sq_nonneg (2*a-e),sq_nonneg (2*b-e),sq_nonneg (2*c-e),sq_nonneg (2*d-e)]

-- p.27 | 定理 3 的等号条件。各行除以本行之和后完全相同。
theorem holder_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (A : Fin m → Fin n → ℝ)
    (ha : ∀ i j, 0 < A i j) :
    (∑ j, (∏ i, A i j) ^ (1 / (m : ℝ))) ^ m = (∏ i, ∑ j, A i j) ↔
    ∀ i k j, A i j / (∑ l, A i l) = A k j / (∑ l, A k l) := by
  let S := fun i => ∑ j, A i j
  haveI : NeZero n := ⟨hn.ne'⟩
  have hs (i) : 0 < S i := sum_pos (fun j _ => ha i j) univ_nonempty
  have hp : 0 < ∏ i, S i := prod_pos (fun i _ => hs i)
  have hm' : 0 < (m : ℝ) := by positivity
  let B := fun i j => A i j / S i
  let G := fun j => (∏ i, B i j) ^ (1 / (m : ℝ))
  let M := fun j => (∑ i, B i j) / m
  have hw : ∑ _i : Fin m, (1 / (m : ℝ)) = 1 := by simp [hm'.ne']
  have key (j : Fin n) : G j ≤ M j ∧ (G j = M j ↔ ∀ i, B i j = M j) := by
    have hb (i) : 0 ≤ B i j := (div_pos (ha i j) (hs i)).le
    have h := And.intro (Real.geom_mean_le_arith_mean_weighted univ (fun _ => 1/(m:ℝ))
      (fun i => B i j) (fun i _ => by positivity) hw (fun i _ => hb i))
      (Real.geom_mean_eq_arith_mean_weighted_iff univ (fun _ => 1/(m:ℝ))
      (fun i => B i j) (fun i _ => by positivity) hw (fun i _ => hb i))
    rw [Real.finset_prod_rpow univ (fun i => B i j) (fun i _ => hb i), ← Finset.mul_sum] at h
    simpa [G,M,div_eq_mul_inv,hm'.ne',mul_comm] using h
  have normrow (i : Fin m) : ∑ j, B i j = 1 := by
    unfold B
    rw [← Finset.sum_div]
    exact div_self (hs i).ne'
  have hM : ∑ j, M j = 1 := by
    unfold M
    rw [← Finset.sum_div,Finset.sum_comm]
    simp [normrow,hm'.ne']
  have numer (j : Fin n) : 0 ≤ ∏ i, A i j := (prod_pos (fun i _ => ha i j)).le
  have hG : (∑ j, G j) = (∑ j, (∏ i, A i j) ^ (1 / (m : ℝ))) / (∏ i, S i) ^ (1/(m:ℝ)) := by
    simp only [G,B,prod_div_distrib,fun j => Real.div_rpow (numer j) hp.le,← Finset.sum_div]
  have hz : 0 ≤ ∑ j, G j := by
    rw [hG]
    exact div_nonneg (sum_nonneg fun j _ => Real.rpow_nonneg (numer j) _) (by positivity)
  have hiff : (∑ j, G j)^m = 1 ↔ ∑ j, G j = ∑ j, M j := by
    rw [hM]
    constructor
    · intro h
      rcases lt_trichotomy (∑ j, G j) 1 with hlt|he|hgt
      · have hx := pow_lt_pow_left₀ hlt hz hm.ne'
        rw [h,one_pow] at hx
        exact (lt_irrefl _ hx).elim
      · exact he
      · have hx := pow_lt_pow_left₀ hgt (by norm_num) hm.ne'
        rw [h,one_pow] at hx
        exact (lt_irrefl _ hx).elim
    · intro h
      rw [h,one_pow]
  rw [hG,div_pow,← Real.rpow_mul_natCast hp.le,one_div,inv_mul_cancel₀ hm'.ne', Real.rpow_one,
    div_eq_iff hp.ne',one_mul] at hiff
  simp only [one_div]
  refine hiff.trans ?_
  simp only [one_div] at hG
  rw [← hG,Finset.sum_eq_sum_iff_of_le (fun j _ => (key j).1)]
  constructor
  · intro h i k j
    have he := (key j).2.mp (h j (mem_univ j))
    exact (he i).trans (he k).symm
  · intro h j _
    apply (key j).2.mpr
    intro i
    have hb : ∀ k, B k j = B i j := fun k => h k i j
    unfold M
    simp only [hb,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
end ExtraB12

#print axioms ExtraB12.ex215_general
#print axioms ExtraB12.ex15_step
#print axioms ExtraB12.holder_eq
