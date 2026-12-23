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
namespace V2AM
variable {ι : Type} [DecidableEq ι] (a : ι → ℝ)
omit [DecidableEq ι] in
private theorem cheb (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i∈s, ∀ j∈s, a i≤a j → f i≤f j) :
    (∑ i∈s, a i)*(∑ i∈s, f i)≤s.card*∑ i∈s, a i*f i := by
  have h (i : ι) (hi : i∈s) (j : ι) (hj : j∈s) :
      a i*f j+a j*f i≤a i*f i+a j*f j := by
    rcases le_total (a i) (a j) with e|e
    · linarith only [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr (hf i hi j hj e))]
    linarith only [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr (hf j hj i hi e))]
  have k := sum_le_sum (s:=s) (fun i hi => sum_le_sum (s:=s) (fun j hj => h i hi j hj))
  simp only [sum_add_distrib,← mul_sum,← sum_mul,sum_const,nsmul_eq_mul] at k
  have j : (∑ i∈s, a i*((s.card:ℝ)*f i))=s.card*∑ i∈s,a i*f i := by
    rw [mul_sum]
    apply sum_congr rfl
    intros; ring
  linarith only [k,j]
omit [DecidableEq ι] in
private theorem amgm (s : Finset ι) (ha : ∀ i, 0<a i) :
    s.card*(∏ i∈s,a i) ≤ ∑ i∈s, a i^s.card := by
  by_cases h : s.card=0
  · rw [card_eq_zero.mp h]; simp
  have h0 : 0<(s.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have m := Real.geom_mean_le_arith_mean_weighted s (fun _ => (s.card:ℝ)⁻¹) (fun i => a i^s.card)
    (by intros; positivity)
    (by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ h0.ne'])
    (fun i _ => pow_nonneg (ha i).le _)
  simp only [Real.pow_rpow_inv_natCast (ha _).le h, ←mul_sum] at m
  exact (le_inv_mul_iff₀ h0).mp m
private theorem prod1 (s : Finset ι) (m : ℝ) (hm : 0≤m) (h : ∀ i∈s,m≤a i) :
    m^s.card*(∑ i∈s,a i)≤m*(∏ i∈s,a i)+((s.card:ℝ)-1)*m^(s.card+1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have u := h i (mem_insert_self _ _)
    have v := fun j hj => h j (mem_insert_of_mem hj)
    have k : m^s.card ≤ ∏ i∈s, a i := by
      rw [←prod_const]
      exact prod_le_prod (fun _ _ => hm) v
    rw [card_insert_of_not_mem hi,sum_insert hi,prod_insert hi,Nat.cast_add,Nat.cast_one]
    have t := mul_le_mul_of_nonneg_left (ih v) hm
    simp only [pow_succ] at t ⊢
    linarith only [t,mul_nonneg (mul_nonneg hm (sub_nonneg.mpr u)) (sub_nonneg.mpr k)]
private theorem prod2 (s : Finset ι) (ha : ∀ i, 0<a i) (m : ℝ) (hm : 0≤m) (h : ∀ i∈s,m≤a i) :
    m*(∏ i∈s,a i)*(∑ i∈s,1/a i) ≤ m^s.card+((s.card:ℝ)-1)*(∏ i∈s,a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have u := h i (mem_insert_self _ _)
    have v := fun j hj => h j (mem_insert_of_mem hj)
    have k : m^s.card ≤ ∏ i∈s, a i := by
      rw [←prod_const]
      exact prod_le_prod (fun _ _ => hm) v
    rw [card_insert_of_not_mem hi,sum_insert hi,prod_insert hi,Nat.cast_add,Nat.cast_one,pow_succ]
    have e : a i*(1/a i)=1 := by field_simp [(ha i).ne']
    linarith only [mul_le_mul_of_nonneg_left (ih v) (ha i).le,
      mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr k),
      congrArg (fun t : ℝ => t*m*(∏ i∈s,a i)) e]
private theorem first (n : ℕ) (s : Finset ι) (hn : s.card=n) (ha : ∀ i,0≤a i) :
    (∑ i∈s, a i)*(∑ i∈s,a i^(n-1)) ≤ ((n:ℝ)-1)*(∑ i∈s,a i^n)+n*(∏ i∈s,a i) := by
  induction n generalizing s with
  | zero => rw [card_eq_zero.mp hn]; simp
  | succ n ih =>
    by_cases e : n=0
    · subst n
      obtain ⟨i,rfl⟩ := card_eq_one.mp hn
      simp
    obtain ⟨i,hi,h⟩ := exists_min_image s a (card_pos.mp (by omega))
    let t := s.erase i
    have ht : t.card=n := by unfold t; rw [card_erase_of_mem hi,hn]; omega
    have hmin (j : ι) (hj : j∈t) : a i≤a j := h j (mem_erase.mp hj).2
    have p := prod1 a t (a i) (ha i) hmin
    rw [ht] at p
    have m := mul_le_mul_of_nonneg_left (ih t ht) (ha i)
    have q := cheb a t (fun j => (a j-a i)*a j^(n-1)) (by
      intro j hj k hk hjk
      exact mul_le_mul (sub_le_sub hjk le_rfl) (pow_le_pow_left₀ (ha j) hjk _)
        (pow_nonneg (ha j) _) (sub_nonneg.mpr (hmin k hk)))
    have g (j : ι) : (a j-a i)*a j^(n-1) = a j^n-a i*a j^(n-1) := by
      rw [sub_mul,← pow_succ', Nat.sub_add_cancel (by omega : 1≤n)]
    have g' (j : ι) : a j*(a j^n-a i*a j^(n-1))=a j^(n+1)-a i*a j^n := by
      have v : a j*a j^(n-1)=a j^n := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1≤n)]
      rw [mul_sub,←pow_succ',mul_left_comm (a j) (a i),v]
    simp only [ht,g,g',sum_sub_distrib,←mul_sum] at q
    rw [←insert_erase hi,sum_insert (not_mem_erase i s),sum_insert (not_mem_erase i s),
      sum_insert (not_mem_erase i s),prod_insert (not_mem_erase i s),Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    unfold t at p m q
    rw [pow_succ (a i)] at p ⊢
    linarith only [p,m,q]
theorem ex259 (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i,0≤a i) :
    (∑ i, a i)*(∑ i,a i^(n-1)) ≤ ((n:ℝ)-1)*(∑ i,a i^n)+n*(∏ i,a i) :=
  first a n univ (by simp) ha
private theorem second (n : ℕ) (s : Finset ι) (hn : s.card=n) (ha : ∀ i,0<a i) :
    (∏ i∈s,a i)*(∑ i∈s,a i)*(∑ i∈s,1/a i) ≤ (∑ i∈s,a i^n)+(n:ℝ)*(n-1)*(∏ i∈s,a i) := by
  induction n generalizing s with
  | zero => rw [card_eq_zero.mp hn]; simp
  | succ n ih =>
    by_cases e : n=0
    · subst n
      obtain ⟨i,rfl⟩ := card_eq_one.mp hn
      simp
    obtain ⟨i,hi,h⟩ := exists_min_image s a (card_pos.mp (by omega))
    let t := s.erase i
    have ht : t.card=n := by unfold t; rw [card_erase_of_mem hi,hn]; omega
    have hmin (j : ι) (hj : j∈t) : a i≤a j := h j (mem_erase.mp hj).2
    have p := prod2 a t ha (a i) (ha i).le hmin
    rw [ht] at p
    have m := mul_le_mul_of_nonneg_left (ih t ht) (ha i).le
    have q := cheb a t (fun j => a j^n) (fun j _ k _ hjk => pow_le_pow_left₀ (ha j).le hjk _)
    simp only [ht,←pow_succ'] at q
    have v := amgm a t ha
    rw [ht] at v
    have u : 0≤(∑ j∈t,a j)-n*a i := by
      have z := sum_le_sum (s:=t) hmin
      rw [sum_const,nsmul_eq_mul,ht] at z
      exact sub_nonneg.mpr z
    have j : (∏ j∈t,a j)*((∑ j∈t,a j)-n*a i) ≤
        (∑ j∈t,a j^(n+1))-a i*(∑ j∈t,a j^n) := by
      apply le_of_mul_le_mul_left _ (show 0<(n:ℝ) by exact_mod_cast Nat.pos_of_ne_zero e)
      linarith only [q,mul_le_mul_of_nonneg_right v u]
    have ai : a i*(1/a i)=1 := by field_simp [(ha i).ne']
    have g := congrArg (fun z : ℝ => z*(∏ j∈t,a j)*(a i+∑ j∈t,a j)) ai
    rw [←insert_erase hi,sum_insert (not_mem_erase i s),sum_insert (not_mem_erase i s),
      sum_insert (not_mem_erase i s),prod_insert (not_mem_erase i s),Nat.cast_add,Nat.cast_one,
      pow_succ (a i)]
    have f := mul_le_mul_of_nonneg_left p (ha i).le
    unfold t at f m j g
    linarith only [f,m,j,g]
theorem ex2510 (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i,0<a i) :
    (∏ i,a i)*(∑ i,a i)*(∑ i,1/a i) ≤ (∑ i,a i^n)+(n:ℝ)*(n-1)*(∏ i,a i) :=
  second a n univ (by simp) ha
end V2AM

#print axioms V2AM.ex259
#print axioms V2AM.ex2510
