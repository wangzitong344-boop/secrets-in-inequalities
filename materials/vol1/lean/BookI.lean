import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace BookI
open Finset
set_option maxHeartbeats 800000

private lemma reflectSum (f : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ range (k+1), f (k-i)) = ∑ i ∈ range (k+1), f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ' (fun i => f (k+1-i)), sum_range_succ f]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, ih]

private lemma convolution_le (n : ℕ) (u v : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    (∑ k ∈ range n, ∑ i ∈ range (k+1), u i * v (k-i)) ≤
    (∑ i ∈ range n, u i) * (∑ j ∈ range n, v j) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have h (k : ℕ) : (∑ i ∈ range (k+1), u i * v (k-i)) =
        (∑ i ∈ range k, u (i+1)*v (k-(i+1))) + u 0 * v k := by
      rw [sum_range_succ']
      simp
    have he : (∑ k ∈ range (n+1), ∑ i ∈ range k, u (i+1)*v (k-(i+1))) =
        ∑ k ∈ range n, ∑ i ∈ range (k+1), u (i+1)*v (k-i) := by
      rw [sum_range_succ']
      simp [Nat.succ_sub_succ_eq_sub]
    have hg := ih (fun i => u (i+1)) (fun i => hu (i+1))
    have hle : (∑ j ∈ range n, v j) ≤ ∑ j ∈ range (n+1), v j := by
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (hv n)
    simp only [h, sum_add_distrib, ← Finset.mul_sum, he]
    rw [sum_range_succ' u, add_mul]
    exact add_le_add (hg.trans (mul_le_mul_of_nonneg_left hle
      (sum_nonneg (fun i _ => hu (i+1))))) le_rfl

private lemma diagonal_bound (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (k : ℕ) :
    ((k:ℝ)+1)^2 / (∑ i ∈ range (k+1), (a i)^2) ≤
    ∑ i ∈ range (k+1), (1 / a i) * (1 / a (k-i)) := by
  let w := fun i => a i * a (k-i)
  have hw (i) : 0 < w i := mul_pos (ha i) (ha _)
  have hp : 0 < ∑ i ∈ range (k+1), w i :=
    sum_pos (fun i _ => hw i) (nonempty_range_iff.mpr (Nat.succ_ne_zero k))
  have h := Finset.sq_sum_div_le_sum_sq_div (range (k+1)) (fun _ => (1:ℝ))
    (g := w) (fun i _ => hw i)
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one, one_pow] at h
  have hle : (∑ i ∈ range (k+1), w i) ≤ ∑ i ∈ range (k+1), (a i)^2 := by
    have hh : (∑ i ∈ range (k+1), 2*w i) ≤
        ∑ i ∈ range (k+1), ((a i)^2 + (a (k-i))^2) := by
      apply sum_le_sum
      intro i _
      unfold w
      linarith only [sq_nonneg (a i-a (k-i))]
    rw [← Finset.mul_sum, sum_add_distrib, reflectSum (fun i => (a i)^2) k] at hh
    linarith only [hh]
  simp only [div_mul_div_comm, one_mul]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hp hle).trans h

-- p.11–12 | 例1.1.15 注（3）猜想全式，对任意 n 成立，数列从 0 编号
theorem ex15_conjecture (n : ℕ) (a : ℕ → ℝ) (ha : ∀ i < n, 0 < a i) :
    (∑ k ∈ range n, ((k:ℝ)+1)^2 / (∑ i ∈ range (k+1), (a i)^2)) ≤
      (∑ i ∈ range n, 1/a i)^2 := by
  let v := fun i => if i < n then a i else 1
  have hv (i : ℕ) : 0 < v i := by
    by_cases hi : i < n
    · simpa only [v, if_pos hi] using ha i hi
    · simp [v, hi]
  have he (i : ℕ) (hi : i < n) : a i = v i := by simp [v, hi]
  have hs (k : ℕ) (hk : k ∈ range n) :
      (∑ i ∈ range (k+1), (a i)^2) = ∑ i ∈ range (k+1), (v i)^2 := by
    apply sum_congr rfl
    intro i hi
    rw [he i (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) (mem_range.mp hk))]
  have hsum : (∑ i ∈ range n, 1/a i) = ∑ i ∈ range n, 1/v i := by
    apply sum_congr rfl
    intro i hi
    rw [he i (mem_range.mp hi)]
  rw [hsum, pow_two]
  have h (i : ℕ) : 0 ≤ 1/v i := (div_pos zero_lt_one (hv i)).le
  refine le_trans ?_ (convolution_le n (fun i => 1/v i) (fun i => 1/v i) h h)
  apply sum_le_sum
  intro k hk
  rw [hs k hk]
  exact diagonal_bound v hv k

end BookI

-- 对每项公开声明检查全部传递公理依赖。

#print axioms BookI.ex15_conjecture
