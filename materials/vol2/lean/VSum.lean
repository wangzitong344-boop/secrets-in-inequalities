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
private theorem pair5111 (x y : ℝ) (hx : 0<x) (hy : 0<y) (h : 1/(1+x^2)+1/(1+y^2)≤1) :
    1/x+1/y ≤ 1/(1+x^2)*(y+1/y)+(x+1/x)*(1/(1+y^2)) := by
  have l : 1≤x*y := by
    field_simp at h
    replace h := (div_le_iff₀ (by positivity)).mp h
    by_contra! e
    linarith only [h,mul_pos (sub_pos.mpr e) (show 0<1+x*y by positivity)]
  have e := mul_nonneg (mul_nonneg (sq_nonneg (x-y)) (show 0≤x+y by positivity)) (sub_nonneg.mpr l)
  field_simp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_nonneg e (show 0 ≤ x*y by positivity)]
theorem ex5111 {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0<x i) (h : ∑ i, 1/(1+x i^2)=1) :
    ((n:ℝ)-1)*(∑ i, 1/x i) ≤ ∑ i, x i := by
  have aux (i j : Fin n) :
      1/x i+1/x j ≤ 1/(1+x i^2)*(x j+1/x j)+(x i+1/x i)*(1/(1+x j^2)) := by
    by_cases e : i=j
    · subst j
      have t : 1/(1+x i^2)*(x i+1/x i)=1/x i := by
        have := hx i
        field_simp
        ring_nf
        simp
      rw [mul_comm (x i+1/x i),t]
    apply pair5111 _ _ (hx i) (hx j)
    have g : ∑ k ∈ ({i,j} : Finset (Fin n)), 1/(1+x k^2) ≤ ∑ k, 1/(1+x k^2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro k _ _
      positivity
    rw [h] at g
    simpa [e] using g
  have v := Finset.sum_le_sum (s:=univ) (fun i _ => Finset.sum_le_sum (s:=univ) (fun j _ => aux i j))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,h] at v
  linarith only [v]
end Rev

#print axioms Rev.ex5111
