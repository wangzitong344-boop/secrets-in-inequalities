import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Group.Fin.Basic
open Real Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
namespace V2AL
theorem q35 (n : ℕ) [NeZero n] (hn : 4≤n) (a : Fin n → ℝ)
    (ha : ∀ i, 0≤a i) (h : ∑ i, a i = 3) :
    ∑ i, a i*a (i+1)*(a (i+1)+a (i+1+1)) ≤ 4 := by
  let e := Equiv.addRight (1 : Fin n)
  have no (i : Fin n) : i≠e i ∧ i≠e (e i) ∧ i≠e (e (e i)) := by
    change i≠i+1 ∧ i≠i+1+1 ∧ i≠i+1+1+1
    simp only [ne_eq,Fin.ext_iff,Fin.val_add_eq_ite,Fin.val_one',Nat.mod_eq_of_lt (show 1<n by omega)]
    split_ifs <;> omega
  have four (i : Fin n) : a i+a (e i)+a (e (e i))+a (e (e (e i))) ≤ 3 := by
    have t := sum_le_sum_of_subset_of_nonneg (show ({i,e i,e (e i),e (e (e i))} : Finset (Fin n)) ⊆ univ from subset_univ _)
      (fun j _ _ => ha j)
    simp only [sum_insert (show i∉({e i,e (e i),e (e (e i))} : Finset (Fin n)) by simp [(no i).1,(no i).2.1,(no i).2.2]),
      sum_insert (show e i∉({e (e i),e (e (e i))} : Finset (Fin n)) by simp [(no i).1,(no i).2.1,(no (e i)).1,(no (e i)).2.1]),
      sum_insert (show e (e i)∉({e (e (e i))} : Finset (Fin n)) by simp [(no i).1,(no (e (e i))).1]),
      sum_singleton,h] at t
    linarith only [t]
  let r := fun i => a (e.symm i)+a (e i)
  have adj (i : Fin n) : r i+r (e i) ≤ 3 := by
    have j := four (e.symm i)
    unfold r
    simp only [Equiv.symm_apply_apply,Equiv.apply_symm_apply] at j ⊢
    linarith only [j]
  obtain ⟨u,_,hu⟩ := exists_max_image univ r univ_nonempty
  let m := r u
  have hm : 0≤m := add_nonneg (ha _) (ha _)
  let w := fun i => a i*(m-r i)
  have wn (i : Fin n) : 0≤w i := mul_nonneg (ha _) (sub_nonneg.mpr (hu i (mem_univ _)))
  have wu : e.symm u≠e u := by
    intro k
    exact (no u).2.1 (by simpa only [Equiv.apply_symm_apply] using congrArg e k)
  have t := sum_le_sum_of_subset_of_nonneg (show ({e.symm u,e u} : Finset (Fin n)) ⊆ univ from subset_univ _)
      (fun j _ _ => wn j)
  rw [sum_insert (show e.symm u∉({e u} : Finset (Fin n)) by simp only [mem_singleton]; exact wu),sum_singleton] at t
  have hmu : m*(2*m-3) ≤ ∑ i, w i := by
    have p := adj (e.symm u)
    rw [Equiv.apply_symm_apply] at p
    apply le_trans _ t
    unfold w
    have q : m=a (e.symm u)+a (e u) := rfl
    have g : r (e.symm u)+m≤3 := p
    have f : m+r (e u)≤3 := adj u
    linarith only [congrArg (fun z : ℝ => z*(2*m-3)) q,
      mul_le_mul_of_nonneg_left g (ha (e.symm u)),mul_le_mul_of_nonneg_left f (ha (e u))]
  let E := ∑ i, a i*a (e i)
  have j : (∑ i, a i*r i)=2*E := by
    have g := Equiv.sum_comp e (fun i => a i*a (e.symm i))
    simp only [Equiv.symm_apply_apply] at g
    unfold r E
    simp only [mul_add,sum_add_distrib]
    rw [←g]
    simp only [mul_comm (a (e _)) (a _)]
    ring
  have bound : E≤m*(3-m) := by
    unfold w at hmu
    simp only [mul_sub,sum_sub_distrib,← sum_mul,h,j] at hmu
    linarith only [hmu]
  have b : (∑ i, a i*a (e i)*r i) ≤ E*m := by
    unfold E
    rw [sum_mul]
    exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hu i hi) (mul_nonneg (ha _) (ha _)))
  have k : E*m≤4 := by
    linarith only [mul_le_mul_of_nonneg_right bound hm,mul_nonneg (sq_nonneg (m-2)) (show 0≤m+1 by linarith)]
  apply le_trans _ (b.trans k)
  have g := Equiv.sum_comp e (fun i => a i*a (e i)*a (e.symm i))
  simp only [Equiv.symm_apply_apply] at g
  change (∑ i, a i*a (e i)*(a (e i)+a (e (e i)))) ≤ _
  unfold r
  simp only [mul_add,sum_add_distrib]
  rw [←g,add_comm]
  exact le_of_eq (by congr 1; apply sum_congr rfl; intros; ring)
end V2AL

#print axioms V2AL.q35
