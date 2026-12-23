import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 10000000
namespace Extra80

variable {n : ℕ}
noncomputable def Q (s : Finset (Fin n)) (x : Fin n → ℝ) := ∑ i ∈ s,x i^2
noncomputable def F (K : ℝ) (x : Fin n → ℝ) := Q univ x+K*(∏ i,x i)
def box (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0≤x i) ∧ ∑ i,x i=(n:ℝ)}

variable (K : ℝ)
private theorem minPair (n : ℕ) :
    ∃ x∈box n,(∀ y∈box n,F K x≤F K y) ∧
      ∀ y∈box n,F K y≤F K x → Q univ x≤Q univ y := by
  have ne : (box n).Nonempty := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  have closed : IsClosed (box n) := by
    change IsClosed ({x : Fin n → ℝ | ∀ i,0≤x i} ∩ {x | ∑ i,x i=(n:ℝ)})
    change IsClosed (Set.Ici (fun _ : Fin n => (0:ℝ)) ∩ {x | ∑ i,x i=(n:ℝ)})
    exact isClosed_Ici.inter
      (isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const)
  have cp : IsCompact (box n) := by
    apply IsCompact.of_isClosed_subset (isCompact_Icc (a:=fun _ : Fin n => (0:ℝ))
      (b:=fun _ : Fin n => (n:ℝ))) closed
    intro x hx
    exact ⟨hx.1,fun i => (single_le_sum (f:=x) (fun j _ => hx.1 j) (mem_univ i)).trans_eq hx.2⟩
  have cq : Continuous (Q (univ : Finset (Fin n))) := by
    unfold Q
    exact continuous_finset_sum _ (fun i _ => (continuous_apply i).pow 2)
  have cf : Continuous (F (n:=n) K) := by
    unfold F
    exact cq.add (continuous_const.mul (continuous_finset_prod _ (fun i _ => continuous_apply i)))
  obtain ⟨y,hy,hf⟩ := cp.exists_isMinOn ne cf.continuousOn
  have w := cp.inter_right (isClosed_le cf (continuous_const (y:=F K y)))
  obtain ⟨x,hx,hm⟩ := w.exists_isMinOn ⟨y,hy,le_refl (F K y)⟩ cq.continuousOn
  exact ⟨x,hx.1,fun z hz => le_trans (show F K x≤F K y from hx.2) (hf hz),fun z hz h => hm ⟨hz,h.trans (show F K x≤F K y from hx.2)⟩⟩

private theorem equalPos (x : Fin n → ℝ) (hx : x∈box n) (hf : ∀ y∈box n,F K x≤F K y)
    (hm : ∀ y∈box n,F K y≤F K x → Q univ x≤Q univ y)
    (i j : Fin n) (pi : 0<x i) (pj : 0<x j) : x i=x j := by
  by_cases e : i=j
  · rw [e]
  let s := ((univ : Finset (Fin n)).erase i).erase j
  have hi : i∉insert j s := by simp [s,e]
  have hj : j∉s := by simp [s]
  have h : insert i (insert j s)=univ := by
    unfold s
    rw [insert_erase (mem_erase.mpr ⟨Ne.symm e,mem_univ j⟩),insert_erase (mem_univ i)]
  have pair (y : Fin n → ℝ) :
      F K y=Q s y+(y i+y j)^2+y i*y j*(K*(∏ k ∈ s,y k)-2) := by
    unfold F Q
    rw [← h,sum_insert hi,sum_insert hj,prod_insert hi,prod_insert hj]
    ring
  have aux (u v : ℝ) (hu : 0≤u) (hv : 0≤v) (eq : u+v=x i+x j) :
      ∃ y∈box n,F K y=F K x+(u*v-x i*x j)*(K*(∏ k ∈ s,x k)-2) ∧
        Q univ y=Q univ x+u^2+v^2-x i^2-x j^2 := by
    let y := fun k => if k=i then u else if k=j then v else x k
    have yi : y i=u := by simp [y]
    have yj : y j=v := by simp [y,Ne.symm e]
    have same (k : Fin n) (hk : k∈s) : y k=x k := by
      simp [s] at hk
      simp [y,hk]
    have su : ∑ k ∈ s,y k=∑ k ∈ s,x k := sum_congr rfl same
    have qu : Q s y=Q s x := sum_congr rfl (fun k hk => congrArg (fun a : ℝ => a^2) (same k hk))
    have vu : (∏ k ∈ s,y k)=∏ k ∈ s,x k := prod_congr rfl same
    refine ⟨y,⟨?_,?_⟩,?_,?_⟩
    · intro k
      unfold y
      split_ifs <;> first | assumption | exact hx.1 k
    · rw [← hx.2,← h,sum_insert hi,sum_insert hj,sum_insert hi,sum_insert hj,yi,yj,su]
      linarith only [eq]
    · rw [pair y,pair x,qu,vu,yi,yj,eq]
      ring
    · unfold Q
      rw [← h,sum_insert hi,sum_insert hj,sum_insert hi,sum_insert hj,yi,yj]
      unfold Q at qu
      rw [qu]
      ring
  obtain ⟨z,hz,g,_⟩ := aux (x i+x j) 0 (by positivity) le_rfl (by ring)
  have l : K*(∏ k ∈ s,x k)≤2 := by
    apply le_of_mul_le_mul_left _ (mul_pos pi pj)
    linarith only [g,hf z hz]
  obtain ⟨y,hy,p,q⟩ := aux ((x i+x j)/2) ((x i+x j)/2) (by positivity) (by positivity) (by ring)
  have r : F K y≤F K x := by
    linarith only [p,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x i-x j)) (sub_nonpos.mpr l)]
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linarith only [hm y hy r,q,sq_nonneg (x i-x j)]


theorem note80 (hn : 2≤n) (y : Fin n → ℝ) (hy : y∈box n) :
    min ((n:ℝ)+K) ((n:ℝ)^2/(n-1)) ≤ Q univ y+K*(∏ i,y i) := by
  obtain ⟨x,hx,hf,hm⟩ := minPair K n
  refine le_trans ?_ (hf y hy)
  have hn' : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  by_cases z : ∃ i,x i=0
  · obtain ⟨i,zi⟩ := z
    refine le_trans (min_le_right _ _) ?_
    unfold F Q
    rw [prod_eq_zero (mem_univ i) zi,mul_zero,add_zero,← add_sum_erase _ _ (mem_univ i),zi]
    have t := hx.2
    rw [← add_sum_erase _ _ (mem_univ i),zi,zero_add] at t
    have l := sum_mul_sq_le_sq_mul_sq (univ.erase i) (fun _ => (1:ℝ)) x
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,t,card_erase_of_mem (mem_univ i),
      card_univ,Fintype.card_fin,Nat.cast_sub (show 1≤n by omega),Nat.cast_one] at l
    rw [div_le_iff₀ (by linarith)]
    linarith only [l]
  push_neg at z
  have eq (i j : Fin n) := equalPos K x hx hf hm i j ((hx.1 i).lt_of_ne (z i).symm) ((hx.1 j).lt_of_ne (z j).symm)
  have e (i : Fin n) : x i=1 := by
    have f := hx.2
    rw [sum_congr rfl (show ∀ j ∈ (univ : Finset (Fin n)), x j=x i from fun j _ => eq j i),
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at f
    apply mul_left_cancel₀ (show (n:ℝ)≠0 by linarith)
    linarith
  refine le_trans (min_le_left _ _) ?_
  unfold F Q
  simp [e]
end Extra80

#print axioms Extra80.note80
