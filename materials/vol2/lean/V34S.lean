import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 1200
namespace V34
private noncomputable def f438 (n : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ range n,((i:ℝ)+1)*u^i

private lemma poly438 (n : ℕ) (u : ℝ) :
    f438 n u*(u-1)^2 = 1-((n:ℝ)+1-n*u)*u^n := by
  induction n with
  | zero => simp [f438]
  | succ n ih =>
    unfold f438 at *
    rw [sum_range_succ,Nat.cast_succ,pow_succ u n,add_mul,ih]
    ring

private lemma mono438 (n : ℕ) (t r : ℝ) (ht : 0<t) (hr : t≤r) :
    f438 n r*t^n ≤ f438 n t*r^n := by
  have rp : 0<r := ht.trans_le hr
  induction n with
  | zero => simp [f438]
  | succ n ih =>
    have q : 0≤f438 n r := by unfold f438; exact sum_nonneg (fun i _ => by positivity)
    have w := mul_le_mul_of_nonneg_left hr (show 0≤f438 n r*t^n by positivity)
    have z := mul_le_mul_of_nonneg_right ih rp.le
    unfold f438 at *
    rw [sum_range_succ,sum_range_succ,pow_succ,pow_succ]
    linarith only [w,z,mul_le_mul_of_nonneg_left hr (show 0≤((n:ℝ)+1)*r^n*t^n by positivity)]

private lemma scalar438 (n : ℕ) (t y : ℝ) (hn : 0<(n:ℝ)) (ht : 0<t) (hy : 0<y)
    (e : (n:ℝ)*t+y=n+1) :
    t^n*n*(n+1)*(t-1)^2 ≤ exp 1*t*(1-y*t^n) := by
  let r := 1/(n:ℝ)+1
  have rp : 0<r := by dsimp [r];positivity
  have nr : (n:ℝ)*r=n+1 := by dsimp [r];field_simp;ring
  have tr : t≤r := le_of_mul_le_mul_left (by linarith) hn
  have exp1 : r^n ≤ exp 1 := by
    have q := pow_le_pow_left₀ rp.le (show r≤exp (1/n) from Real.add_one_le_exp _) n
    rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hn.ne'] at q
    exact q
  have fr : f438 n r=(n:ℝ)^2 := by
    have z := poly438 n r
    rw [show (n:ℝ)+1-n*r=0 by linarith,zero_mul,sub_zero,show r-1=1/(n:ℝ) by dsimp [r];ring] at z
    field_simp at z
    exact z
  have cmp : f438 n r*t^n*r ≤ f438 n t*r^n*t := by
    cases n with
    | zero => simp [f438]
    | succ k =>
      have q := mul_le_mul_of_nonneg_right (mono438 k t r ht tr) (show 0≤r*t by positivity)
      unfold f438 at *
      rw [sum_range_succ,sum_range_succ,pow_succ,pow_succ]
      linarith only [q]
  rw [fr,show (n:ℝ)^2*t^n*r=t^n*n*(n+1) by rw [← nr];ring] at cmp
  have f0 : 0≤f438 n t := by unfold f438; exact sum_nonneg (fun i _ => by positivity)
  have cmp2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left exp1 f0) ht.le
  have q := mul_le_mul_of_nonneg_right (cmp.trans cmp2) (sq_nonneg (t-1))
  have g := poly438 n t
  rw [show (n:ℝ)+1-n*t=y by linarith] at g
  rw [← g]
  linarith only [q]

private lemma aux438 {ι : Type} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s,0<a i) (h : ∑ i ∈ s,a i=s.card) :
    (∏ i ∈ s,a i)≤1 ∧
    (∏ i ∈ s,a i)*((∑ i ∈ s,1/a i)-s.card) ≤ exp 1*(1-∏ i ∈ s,a i) := by
  classical
  induction s using Finset.strongInductionOn generalizing a
  rename_i s ih
  rcases s.eq_empty_or_nonempty with e|e
  · simp [e]
  obtain ⟨i,hi,hm⟩ := s.exists_min_image a e
  let S := s.erase i
  let n := S.card
  have hn : s.card=n+1 := (Finset.card_erase_add_one hi).symm
  rw [← Finset.prod_erase_mul _ _ hi, ← Finset.sum_erase_add _ (fun j => 1/a j) hi,hn,Nat.cast_succ]
  rw [← Finset.sum_erase_add _ _ hi,hn,Nat.cast_succ] at h
  change (∑ j ∈ S,a j)+a i=(n:ℝ)+1 at h
  by_cases h0 : n=0
  · have hS : S=∅ := Finset.card_eq_zero.mp h0
    simp [hS,h0] at h
    simp [show s.erase i=∅ from hS,h0,h]
  have np : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have nn : 1≤n := Nat.pos_of_ne_zero h0
  let t := (∑ j ∈ S,a j)/(n:ℝ)
  have hs (j) (hj : j∈S) : 0<a j := ha _ (Finset.mem_of_mem_erase hj)
  have tp : 0<t := div_pos (sum_pos hs (Finset.card_pos.mp nn)) np
  have ht : (n:ℝ)*t+a i=n+1 := by dsimp [t];rw [mul_div_cancel₀ _ np.ne']; exact h
  have xp := ha i hi
  have ht1 : 1≤t := by
    have q := sum_le_sum (s:=S) (fun j hj => hm j (Finset.mem_of_mem_erase hj))
    rw [sum_const,nsmul_eq_mul] at q
    change (n:ℝ)*a i ≤ ∑ j ∈ S,a j at q
    have tx : a i≤t := by dsimp [t];rw [le_div_iff₀ np,mul_comm];exact q
    nlinarith
  let b := fun j => a j/t
  have b0 (j) (hj : j∈S) : 0<b j := div_pos (hs j hj) tp
  have b1 : ∑ j ∈ S,b j = (n:ℝ) := by
    dsimp [b]
    rw [← Finset.sum_div,div_eq_iff tp.ne']
    linarith
  let P := ∏ j ∈ S,b j
  let U := (∑ j ∈ S,1/b j)-(n:ℝ)
  have pp : 0<P := prod_pos b0
  have hp : P≤1 ∧ P*U≤exp 1*(1-P) := ih S (Finset.erase_ssubset hi) b b0 b1
  have id (j) : a j=t*b j := by dsimp [b];field_simp
  have ep : (∏ j ∈ s.erase i,a j) = t^n*P := by
    exact (prod_congr rfl (fun j _ => id j)).trans (by rw [prod_mul_distrib,prod_const])
  have er : (∑ j ∈ s.erase i,1/a j) = (U+n)/t := by
    dsimp [U]
    rw [sub_add_cancel,Finset.sum_div]
    exact sum_congr rfl (fun j _ => by rw [id j,div_div,mul_comm])
  rw [ep,er]
  have yp : a i*t^n≤1 := by
    have f0 : 0≤f438 n t := by unfold f438; exact sum_nonneg (fun j _ => by positivity)
    have q := mul_nonneg f0 (sq_nonneg (t-1))
    rw [poly438,show (n:ℝ)+1-n*t=a i by linarith] at q
    linarith
  constructor
  · rw [mul_right_comm]
    exact mul_le_one₀ (by rwa [mul_comm]) pp.le hp.1
  · apply le_of_mul_le_mul_left _ tp
    have H1 := mul_le_mul_of_nonneg_left hp.2 (show 0≤a i*t^n by positivity)
    have H2 := mul_le_mul_of_nonneg_right (yp.trans ht1)
      (mul_nonneg (Real.exp_pos 1).le (sub_nonneg.mpr hp.1))
    have H3 := mul_le_mul_of_nonneg_right (scalar438 n t (a i) np tp xp ht) pp.le
    have ee : t*(t^n*P*a i*((U+n)/t+1/a i-(n+1))) =
        a i*t^n*(P*U) + t^n*n*(n+1)*(t-1)^2*P := by
      field_simp
      rw [show a i=(n:ℝ)+1-n*t by linarith]
      ring
    rw [ee]
    linarith only [H1,H2,H3]

theorem ex438 {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i,0<x i) (h : ∑ i,1/x i=(n:ℝ)) :
    1/exp 1*((∑ i,x i)-n) ≤ (∏ i,x i)-1 := by
  have q := (aux438 univ (fun i => 1/x i) (fun i _ => by dsimp;exact one_div_pos.mpr (hx i))
    (by simpa using h)).2
  simp only [one_div,inv_inv,prod_inv_distrib,card_univ,Fintype.card_fin] at q
  have p : 0<∏ i,x i := prod_pos (fun i _ => hx i)
  rw [← one_div] at q
  field_simp at q
  rw [div_le_div_iff_of_pos_right p] at q
  rw [div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _)]
  linarith

end V34

#print axioms V34.ex438
