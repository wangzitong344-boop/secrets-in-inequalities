import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
open Finset
namespace VolOneA

open Real
private theorem pairMean (s : Finset ℕ) (u : ℕ → ℝ) (w : ℝ)
    (hw : 0<w) (hu : ∀ i ∈ s, 0<u i) (hs : ∑ i ∈ s,log (u i)=s.card*log w) :
    (s.card:ℝ)*w ≤ ∑ i ∈ s,u i ∧
    (s.card:ℝ)*(s.card-1)*w^2 ≤ (∑ i ∈ s,u i)^2-(∑ i ∈ s,u i^2) := by
  let v i := log (u i)-log w
  have z : ∑ i ∈ s,v i=0 := by unfold v;rw [sum_sub_distrib,hs,sum_const,nsmul_eq_mul,sub_self]
  have aux (x : ℝ) (h : 0<x) (t : ℝ) (ht : 0<t) :
      t*(1+(log x-log t)) ≤ x := by
    have q := Real.log_le_sub_one_of_pos (div_pos h ht)
    rw [Real.log_div h.ne' ht.ne'] at q
    rw [mul_comm,← le_div_iff₀ ht]
    linarith
  constructor
  · have h := sum_le_sum (s:=s) fun i hi => aux _ (hu i hi) w hw
    change ∑ i ∈ s,w*(1+v i) ≤ _ at h
    rw [← mul_sum,sum_add_distrib,z,add_zero,sum_const,nsmul_eq_mul,mul_one,mul_comm] at h
    exact h
  let S := ∑ i ∈ s,u i
  have row (i : ℕ) (hi : i ∈ s) :
      w^2*((s.card-1:ℝ)*(1+v i)-v i) ≤ u i*S-u i^2 := by
    have h (j : ℕ) (hj : j ∈ s.erase i) : w^2*((1+v i)+v j) ≤ u i*u j := by
      have huj := hu j (mem_of_mem_erase hj)
      have h := aux _ (mul_pos (hu i hi) huj) (w^2) (by positivity)
      rw [log_mul (hu i hi).ne' huj.ne',log_pow] at h
      unfold v
      push_cast at h
      linarith only [h]
    have p := sum_le_sum h
    rw [← mul_sum,← mul_sum,sum_add_distrib,sum_const,card_erase_of_mem hi,
      nsmul_eq_mul,Nat.cast_sub (card_pos.mpr ⟨_,hi⟩),Nat.cast_one,sum_erase_eq_sub hi,sum_erase_eq_sub hi,z] at p
    unfold S
    linarith only [p]
  have g := sum_le_sum row
  rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_add_distrib,z,sum_const,nsmul_eq_mul,
    sum_sub_distrib,← sum_mul] at g
  unfold S at g
  linarith only [g]

private theorem totMean (s : Finset ℕ) (u w : ℕ → ℝ) (hs : 3 ≤ s.card)
    (hu : ∀ i ∈ s, 0<u i) (hw : ∀ i ∈ s, 0<w i)
    (hl : ∀ i ∈ s, ∑ j ∈ s.erase i,log (u j)=(s.erase i).card*log (w i)) :
    (s.card-1:ℝ)*(∑ i ∈ s,u i*w i) ≤ (∑ i ∈ s,u i)^2-(∑ i ∈ s,u i^2) ∧
    (s.card-1:ℝ)*(∑ i ∈ s,w i^2) ≤ (∑ i ∈ s,u i)^2-(∑ i ∈ s,u i^2) := by
  let S := ∑ i ∈ s,u i
  let T := ∑ i ∈ s,u i^2
  have h (i : ℕ) (hi : i∈s) :
      (s.card-1:ℝ)*w i ≤ S-u i ∧
      (s.card-1:ℝ)*(s.card-2)*w i^2 ≤ (S-u i)^2-(T-u i^2) := by
    have e := pairMean (s.erase i) u (w i) (hw i hi) (fun j hj => hu j (mem_of_mem_erase hj)) (hl i hi)
    rw [sum_erase_eq_sub hi,sum_erase_eq_sub hi,card_erase_of_mem hi,
      Nat.cast_sub (by omega),Nat.cast_one,show (s.card:ℝ)-1-1=s.card-2 by ring] at e
    exact e
  constructor
  · have g : ∑ i ∈ s, (s.card-1:ℝ)*(u i*w i) ≤ ∑ i ∈ s,(u i*S-u i^2) := by
      apply sum_le_sum
      intro i hi
      linarith only [mul_le_mul_of_nonneg_left (h i hi).1 (hu i hi).le]
    rw [← mul_sum,sum_sub_distrib,← sum_mul] at g
    unfold S at g
    linarith only [g]
  · have g : ∑ i ∈ s, (s.card-1:ℝ)*(s.card-2)*w i^2 ≤ ∑ i ∈ s, (S^2-T-2*S*u i+2*u i^2) := by
      apply sum_le_sum
      intro i hi
      linarith only [(h i hi).2]
    rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum] at g
    have m : 3 ≤ (s.card:ℝ) := by exact_mod_cast hs
    apply le_of_mul_le_mul_left _ (show 0 < (s.card:ℝ)-2 by linarith)
    unfold S T at g
    linarith only [g]



theorem p125_note (n : ℕ) (hn : 3≤n) (a : ℕ → ℝ) (ha : ∀ i ∈ range n,0<a i)
    (hs : ∏ i ∈ range n,a i=1) :
    1 ≤ ∑ i ∈ range n, 1/((√(n:ℝ)-1)*a i+1)^2 := by
  let s := range n
  let N := (n:ℝ)
  let k := √N-1
  have ns : s.card=n := card_range n
  have hN : 3≤N := by unfold N;exact_mod_cast hn
  have pn : 0<N := by linarith
  have hk : 0<k := by unfold k;nlinarith [sq_sqrt pn.le,sqrt_nonneg N]
  have ek : k^2+2*k=N-1 := by unfold k;linarith only [sq_sqrt pn.le]
  let w := fun i => a i ^ (1/N)
  let u := fun i => w i/a i
  have hw (i : ℕ) (hi : i∈s) : 0<w i := rpow_pos_of_pos (ha i hi) _
  have hu (i : ℕ) (hi : i∈s) : 0<u i := div_pos (hw i hi) (ha i hi)
  have lg : ∑ i ∈ s,log (a i)=0 := by
    rw [← log_prod s a (fun i hi => (ha i hi).ne'),show ∏ i ∈ s,a i=1 from hs,log_one]
  have gl (i : ℕ) (hi : i∈s) : log (w i) = (1/N)*log (a i) := log_rpow (ha i hi) _
  have ul (i : ℕ) (hi : i∈s) : log (u i) = (1/N-1)*log (a i) := by
    unfold u
    rw [log_div (hw i hi).ne' (ha i hi).ne',gl i hi]; ring
  have hh (i : ℕ) (hi : i∈s) :
      ∑ j ∈ s.erase i,log (u j)=(s.erase i).card*log (w i) := by
    rw [sum_erase_eq_sub hi,sum_congr rfl ul,← mul_sum,lg,ul i hi,gl i hi,card_erase_of_mem hi,
      ns,Nat.cast_sub (by omega),Nat.cast_one]
    change _ = (N-1)*_
    field_simp;ring
  obtain ⟨l,r⟩ := totMean s u w (by omega) hu hw hh
  rw [ns] at l r
  let B i := u i+k*w i
  have ip (i : ℕ) (hi : i∈s) : 0<B i := add_pos (hu i hi) (mul_pos hk (hw i hi))
  have H : ∑ i ∈ s,(B i)^2 ≤ (∑ i ∈ s,u i)^2 := by
    have e : ∑ i ∈ s,(B i)^2 = (∑ i ∈ s,u i^2)+2*k*(∑ i ∈ s,u i*w i)+k^2*(∑ i ∈ s,w i^2) := by
      rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold B; ring
    rw [e]
    apply le_of_mul_le_mul_left _ (show 0<N-1 by linarith)
    have k1 := mul_le_mul_of_nonneg_left l (show 0≤2*k by positivity)
    have k2 := mul_le_mul_of_nonneg_left r (sq_nonneg k)
    have k3 := congrArg (fun x => x*((∑ i ∈ s,u i)^2-(∑ i ∈ s,u i^2))) ek
    unfold N at *
    linear_combination k1+k2+k3
  have p : 0 < ∑ i ∈ s,B i^2 := sum_pos (fun i hi => pow_pos (ip i hi) _) (card_pos.mp (by omega))
  have cs := sum_mul_sq_le_sq_mul_sq s B (fun i => 1/(k*a i+1))
  have eq (i : ℕ) (hi : i∈s) : B i*(1/(k*a i+1))=u i := by
    have := ha i hi
    unfold B u
    field_simp;ring
  rw [sum_congr rfl eq] at cs
  apply le_of_mul_le_mul_left _ p
  rw [mul_one]
  simpa only [div_pow,one_pow] using H.trans cs

theorem p125_nine (a : ℕ → ℝ) (ha : ∀ i ∈ range 9,0<a i)
    (hs : ∏ i ∈ range 9,a i=1) :
    1 ≤ ∑ i ∈ range 9, 1/(2*a i+1)^2 := by
  have h := p125_note 9 (by decide) a ha hs
  have e : √(9:ℝ)=3 := by nlinarith [sq_sqrt (show (0:ℝ)≤9 by norm_num),sqrt_nonneg 9]
  simpa [e,show (3:ℝ)-1=2 by norm_num] using h
end VolOneA

#print axioms VolOneA.p125_note
#print axioms VolOneA.p125_nine
