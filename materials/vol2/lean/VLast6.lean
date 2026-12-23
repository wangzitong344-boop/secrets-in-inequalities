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
namespace VLast6

theorem ex529 {n : ℕ} (hn : 0<n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (hp : ∏ i, x i = 1) :
    ∑ i, 1/(1+(∑ j,x j)-x i) ≤ 1 := by
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  let a := fun i => x i ^ ((n:ℝ)⁻¹)
  have ha (i) : 0 < a i := Real.rpow_pos_of_pos (hx i) _
  have hsum : 0 < ∑ i,a i := by
    let j : Fin n := ⟨0,hn⟩
    exact (ha j).trans_le (single_le_sum (fun t _ => (ha t).le) (mem_univ j))
  have term (i j : Fin n) : a j/a i ≤ ((∑ l,x l)-x i+x j)/n := by
    let y := fun l => if l = i then x j else x l
    have hy (l) : 0 ≤ y l := by dsimp [y]; split <;> exact (hx _).le
    have hs : ∑ l,y l = (∑ l,x l)-x i+x j := by
      rw [← sum_erase_add _ y (mem_univ i)]
      have he : ∑ l ∈ univ.erase i,y l = ∑ l ∈ univ.erase i,x l := by
        apply sum_congr rfl
        intro l hl
        exact if_neg (mem_erase.mp hl).1
      rw [he, sum_erase_eq_sub (mem_univ i)]
      simp [y]
    have hq : ∏ l,y l = x j/x i := by
      rw [← prod_erase_mul _ y (mem_univ i)]
      have he : ∏ l ∈ univ.erase i,y l = ∏ l ∈ univ.erase i,x l := by
        apply prod_congr rfl
        intro l hl
        exact if_neg (mem_erase.mp hl).1
      rw [he, eq_div_iff (hx i).ne', mul_right_comm, prod_erase_mul _ x (mem_univ i),hp]
      simp [y]
    have ht := Real.geom_mean_le_arith_mean univ (fun _ => 1) y (by intros; norm_num)
      (by simpa using hN) (fun l _ => hy l)
    simp only [Real.rpow_one,one_mul,sum_const,nsmul_eq_mul,mul_one,card_univ,
      Fintype.card_fin,hs,hq, Real.div_rpow (hx j).le (hx i).le] at ht
    exact ht
  have each (i : Fin n) : 1/(1+(∑ l,x l)-x i) ≤ a i/(∑ l,a l) := by
    have h := single_le_sum (s:=univ) (f:=x) (fun t _ => (hx t).le) (mem_univ i)
    have hi := ha i
    have ht := sum_le_sum (fun j (_ : j ∈ univ.erase i) => term i j)
    rw [← Finset.sum_div, ← Finset.sum_div,sum_erase_eq_sub (mem_univ i),sum_add_distrib,
      sum_const,sum_erase_eq_sub (mem_univ i),nsmul_eq_mul,card_erase_of_mem (mem_univ i),
      card_univ,Fintype.card_fin,Nat.cast_sub (show 1≤n from hn),Nat.cast_one] at ht
    rw [div_le_div_iff₀ hi hN] at ht
    rw [div_le_div_iff₀ (by linarith) hsum]
    apply le_of_mul_le_mul_right _ hN
    linarith only [ht]
  apply (sum_le_sum (fun i (_ : i ∈ univ) => each i)).trans
  rw [← Finset.sum_div,div_self hsum.ne']

end VLast6

#print axioms VLast6.ex529
