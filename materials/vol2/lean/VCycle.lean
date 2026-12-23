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
theorem ex5112 {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, 0<x i)
    (hs : ∑ i, x i^2=(n:ℝ)) (σ : Equiv.Perm (Fin n)) (hne : ∀ i, σ i ≠ i) :
    (n:ℝ)/(n-2 : ℝ) ≤ ∑ i, x i^3/((n:ℝ)-x i^2-x (σ i)^2) := by
  let D (i : Fin n) := (n:ℝ)-x i^2-x (σ i)^2
  have pos (i : Fin n) : 0 < D i := by
    have u : ({i,σ i} : Finset (Fin n)) ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _, ?_⟩
      intro he
      have hc := Finset.card_le_card he
      simp [Ne.symm (hne i)] at hc
      omega
    have ex : ∃ j : Fin n, j ∉ ({i,σ i} : Finset (Fin n)) := by
      by_contra! e
      exact u.2 (fun j _ => e j)
    obtain ⟨t,ht⟩ := ex
    have g : ∑ j ∈ ({i,σ i} : Finset (Fin n)), x j^2 < ∑ j, x j^2 := by
      have v : ∑ j ∈ insert t ({i,σ i} : Finset (Fin n)), x j^2 ≤ ∑ j, x j^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => sq_nonneg _)
      rw [sum_insert ht] at v
      exact lt_of_lt_of_le (lt_add_of_pos_left _ (pow_pos (hx t) 2)) v
    rw [hs] at g
    simp [Ne.symm (hne i)] at g
    unfold D;linarith
  have pn : 0 < (n:ℝ)-2 := by
    have nn : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2 : ∑ i, x (σ i)^2 = (n:ℝ) := (Equiv.sum_comp σ (fun j => x j^2)).trans hs
  have h4 : ∑ i, x (σ i)^4 = ∑ i, x i^4 := Equiv.sum_comp σ (fun j => x j^4)
  have l : 0 ≤ ∑ i, (x i^4+x (σ i)^4+2*(x i^2*x (σ i)^2)-4*x i^2-4*x (σ i)^2+4) := by
    apply sum_nonneg
    intro i _
    linarith only [sq_nonneg (x i^2+x (σ i)^2-2)]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,h2,h4,hs] at l
  have g : 2*(∑ i, x i*D i) ≤ ∑ i, (D i+x i^2*D i) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    linarith only [mul_nonneg (pos i).le (sq_nonneg (x i-1))]
  have u : ∑ i, D i = (n:ℝ)*(n-2:ℝ) := by
    simp only [D,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hs,h2];ring
  have v : ∑ i, x i^2*D i ≤ (n:ℝ)*(n-2:ℝ) := by
    have e (i : Fin n) : x i^2*D i=(n:ℝ)*x i^2-x i^4-x i^2*x (σ i)^2 := by unfold D;ring
    simp only [e,sum_sub_distrib,←mul_sum,hs]
    linarith only [l]
  rw [sum_add_distrib,u] at g
  have w : ∑ i, (2*((n:ℝ)-2)*x i^2-x i*D i) ≤
      ((n:ℝ)-2)^2*∑ i, x i^3/D i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (pos i)).mpr
    linarith only [mul_nonneg (hx i).le (sq_nonneg (((n:ℝ)-2)*x i-D i))]
  rw [sum_sub_distrib,←mul_sum,hs] at w
  apply (div_le_iff₀ pn).mpr
  apply le_of_mul_le_mul_left _ pn
  change _ ≤ ((n:ℝ)-2)*((∑ i, x i^3/D i)*((n:ℝ)-2))
  linarith only [g,v,w]
end Rev

#print axioms Rev.ex5112
