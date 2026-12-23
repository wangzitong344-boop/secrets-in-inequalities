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
namespace V2R
/-- Each unordered pair occurs twice. -/
noncomputable def pairSum {n : ℕ} (a : Fin n → ℝ) :=
  (∑ i, ∑ j ∈ Finset.univ.erase i, (2*a i*a j+√(a i*a j)))/2

private theorem pair (x y : ℝ) (hx : 0<x) (hy : 0<y) (hx1 : x<1) (hy1 : y<1)
    (h : 1/4 ≤ (1-x)*(1-y)) : 2*x*y+√(x*y) ≤ x+y := by
  have hs : x+y≤1 := by nlinarith [sq_nonneg (x-y)]
  have h0 := Real.sqrt_nonneg (x*y)
  have h1 := Real.sq_sqrt (show 0≤x*y by positivity)
  have h2 : 2*√(x*y)≤x+y := by nlinarith [sq_nonneg (x-y)]
  nlinarith [mul_nonneg h0 (show 0≤1-2*√(x*y) by linarith)]

theorem q34 (n : ℕ) (hn : 2≤n) (k : ℝ) :
    (∀ a : Fin n → ℝ, (∀ i, 0<a i ∧ a i<1) →
      (∀ i j, i≠j → 1/4 ≤ (1-a i)*(1-a j)) → k*pairSum a ≤ ∑ i, a i) ↔
      k ≤ 1/((n:ℝ)-1) := by
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hc (i : Fin n) : ((Finset.univ.erase i).card:ℝ)=(n:ℝ)-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (show 1≤n by omega), Nat.cast_one]
  constructor
  · intro H
    have e : √((1:ℝ)/2*(1/2))=1/2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2*(1/2)),Real.sqrt_nonneg ((1:ℝ)/2*(1/2))]
    have t := H (fun _ => 1/2) (by intro; norm_num) (by intros; norm_num)
    unfold pairSum at t
    simp only [e,Finset.sum_const,nsmul_eq_mul,hc, Finset.card_univ,Fintype.card_fin] at t
    rw [le_div_iff₀ hp]
    apply le_of_mul_le_mul_left _ (show 0<(n:ℝ) by linarith)
    linarith only [t]
  intro hk a h hq
  have pos : 0 ≤ pairSum a := by
    unfold pairSum
    apply div_nonneg _ (by norm_num)
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    have hi := (h i).1
    have hj := (h j).1
    positivity
  apply (mul_le_mul_of_nonneg_right hk pos).trans
  rw [one_div,inv_mul_le_iff₀ hp]
  have f (i : Fin n) : (∑ j ∈ Finset.univ.erase i, (2*a i*a j+√(a i*a j))) ≤
      ((n:ℝ)-1)*a i+((∑ j, a j)-a i) := by
    have t := Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j hj =>
      pair (a i) (a j) (h i).1 (h j).1 (h i).2 (h j).2 (hq i j (Finset.mem_erase.mp hj).1.symm))
    conv_rhs at t => rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hc,
          Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    exact t
  have q := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => f i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at q
  unfold pairSum
  linarith only [q]
end V2R

#print axioms V2R.q34
