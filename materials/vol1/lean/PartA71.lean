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

private theorem q71bern (n : ℕ) (t : ℝ) (h : 0<t) (k : t≤1) :
    1-((n:ℝ)+1-n*t)*t^n ≤ (n:ℝ)*(n+1)/2*(1-t)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,mul_le_mul_of_nonneg_left (show t^n ≤ 1 from pow_le_one₀ h.le k)
      (show 0 ≤ ((n:ℝ)+1)*(1-t)^2 by positivity)]

private theorem q71core (n : ℕ) (t v : ℝ) (hn : 0<n) (ht : 0<t) (ht' : t≤1)
    (hv : 0<v) (he : v=(n:ℝ)+1-n*t) :
    8*n/((n:ℝ)+1)^2*(1-v*t^n) ≤ n/t+1/v-((n:ℝ)+1) := by
  have q : 4*(n:ℝ)*t*v ≤ ((n:ℝ)+1)^2 := by rw [he]; linarith only [sq_nonneg ((n:ℝ)+1-2*n*t)]
  have j := q71bern n t ht ht'
  rw [← he] at j
  refine le_trans (mul_le_mul_of_nonneg_left j (show 0 ≤ (8:ℝ)*n/((n:ℝ)+1)^2 by positivity)) ?_
  rw [show (n:ℝ)/t+1/v-((n:ℝ)+1)=n*((n:ℝ)+1)*(1-t)^2/(t*v) by
    field_simp; rw [he]; ring]
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination ((n:ℝ)*(n+1)*(1-t)^2)*q



private theorem q71aux (n : ℕ) (hn : 0<n) (s : Finset ℕ) (a : ℕ → ℝ) (hcard : s.card=n)
    (ha : ∀ i ∈ s, 0<a i) (hs : ∑ i ∈ s,a i = n) (k : ℝ) (hk : 0 ≤ k)
    (hb : n=1 ∨ k ≤ 8*((n:ℝ)-1)/n^2) :
    k*(1-∏ i ∈ s,a i) ≤ (∑ i ∈ s, 1/a i)-(n:ℝ) := by
  induction n generalizing s a k with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n
      obtain ⟨j,rfl⟩ := card_eq_one.mp hcard
      simp at hs
      simp [hs]
    have hn : 0 < n := Nat.pos_of_ne_zero h
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    have hb : k ≤ 8*n/((n:ℝ)+1)^2 := by
      rcases hb with u|u
      · omega
      · simpa only [Nat.cast_succ,add_sub_cancel_right] using u
    obtain ⟨j,hj,hm⟩ := exists_max_image s a (card_pos.mp (by omega))
    have hv := ha j hj
    let u := s.erase j
    have hu : u.card=n := by unfold u; rw [card_erase_of_mem hj,hcard]; simp
    have hua : ∀ i ∈ u, 0<a i := fun i hi => ha i (mem_of_mem_erase hi)
    let t := (∑ i ∈ u,a i)/(n:ℝ)
    have ht : 0<t := div_pos (sum_pos hua (card_pos.mp (by omega))) hp
    have hnt : t*n = ∑ i ∈ u,a i := div_mul_cancel₀ _ hp.ne'
    have he : a j=(n:ℝ)+1-n*t := by
      have z := sum_erase_add s a hj
      rw [hs,Nat.cast_succ] at z
      change (∑ i ∈ u,a i)+a j=_ at z
      linarith only [z,hnt]
    have hv1 : 1 ≤ a j := by
      have z := sum_le_sum hm
      rw [hs,sum_const,hcard,nsmul_eq_mul,Nat.cast_succ] at z
      exact le_of_mul_le_mul_left (by linarith only [z]) (show 0 < (n:ℝ)+1 by positivity)
    have ht' : t ≤ 1 := le_of_mul_le_mul_left (by linarith only [hv1,he]) hp
    have hprod : a j*t^n ≤ 1 := by
      apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
      rw [Real.log_mul hv.ne' (by positivity),Real.log_pow,Real.log_one]
      linarith only [Real.log_le_sub_one_of_pos hv,
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht) hp.le,he]
    have hk' : n=1 ∨ k*(a j*t^n)*t ≤ 8*((n:ℝ)-1)/n^2 := by
      by_cases hn' : n=1
      · exact Or.inl hn'
      right
      calc
        _ ≤ k*1*1 := mul_le_mul (mul_le_mul_of_nonneg_left hprod hk) ht' ht.le (by positivity)
        _ ≤ 8*n/((n:ℝ)+1)^2 := by simpa using hb
        _ ≤ _ := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hn2 : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
          nlinarith
    have hnrm : ∑ i ∈ u, a i/t = n := by rw [← sum_div,← hnt,mul_comm,mul_div_cancel_right₀ _ ht.ne']
    have hi := ih hn u (fun i => a i/t) hu (fun i h => div_pos (hua i h) ht) hnrm
      (k*(a j*t^n)*t) (by positivity) hk'
    rw [prod_div_distrib,prod_const,hu] at hi
    have inv : ∑ i ∈ u,1/(a i/t) = t*(∑ i ∈ u,1/a i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [div_div_eq_mul_div]; ring
    rw [inv,show k*(a j*t^n)*t*(1-(∏ i ∈ u,a i)/t^n) =
      t*(k*(a j*t^n)-k*a j*(∏ i ∈ u,a i)) by field_simp; ring] at hi
    have hi' : k*(a j*t^n)-k*a j*(∏ i ∈ u,a i) ≤ (∑ i ∈ u,1/a i)-n/t := by
      apply le_of_mul_le_mul_left _ ht
      rw [mul_sub t _ ((n:ℝ)/t),mul_div_cancel₀ _ ht.ne']
      exact hi
    have hmain := (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hprod)).trans (q71core n t (a j) hn ht ht' hv he)
    rw [← prod_erase_mul s a hj,← sum_erase_add s (fun i => 1/a i) hj,Nat.cast_succ]
    unfold u at hi'
    linarith only [hi',hmain]

theorem q71 (n : ℕ) (hn : 0<n) (a : ℕ → ℝ) (ha : ∀ i ∈ range n, 0<a i)
    (hs : ∑ i ∈ range n,a i = n) :
    8*((n:ℝ)-1)/n^2*(1-∏ i ∈ range n,a i) ≤ (∑ i ∈ range n, 1/a i)-(n:ℝ) := by
  have h : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hn)
  exact q71aux n hn (range n) a (card_range n) ha hs _ (by positivity) (Or.inr le_rfl)
end VolOneA

#print axioms VolOneA.q71
