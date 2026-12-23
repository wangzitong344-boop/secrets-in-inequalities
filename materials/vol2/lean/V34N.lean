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
private theorem bern (u : ℝ) (hu : -1≤u) (n : ℕ) :
    1+(n:ℝ)*u ≤ (1+u)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith only [mul_le_mul_of_nonneg_right ih (show 0≤1+u by linarith),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg u)]

private theorem vbound {ι : Type} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (h : ∑ i ∈ s, a i = s.card) :
    (s.card:ℝ)*(1-∏ i ∈ s, a i) ≤ ((s.card:ℝ)-1)*((∑ i ∈ s,(a i)^2)-s.card) := by
  classical
  induction s using Finset.strongInductionOn generalizing a
  rename_i s ih
  rcases s.eq_empty_or_nonempty with e|e
  · simp [e]
  obtain ⟨i,hi,hm⟩ := s.exists_min_image a e
  let S := s.erase i
  let n := S.card
  have hn : (s.card:ℝ)=(n:ℝ)+1 := by
    have z := Finset.card_erase_add_one hi
    exact_mod_cast z.symm
  rw [← Finset.prod_erase_mul _ _ hi, ← Finset.sum_erase_add _ _ hi,hn]
  rw [← Finset.sum_erase_add _ _ hi,hn] at h
  change (∑ j ∈ S,a j)+a i=(n:ℝ)+1 at h
  have ha0 := ha i hi
  have hm1 : a i ≤ 1 := by
    have q := sum_le_sum (s:=S) (fun j hj => hm j (Finset.mem_of_mem_erase hj))
    rw [sum_const,nsmul_eq_mul] at q
    change (n:ℝ)*a i ≤ ∑ j ∈ S,a j at q
    by_contra! hw
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  by_cases h0 : n=0
  · have hS : S=∅ := Finset.card_eq_zero.mp h0
    simp [hS,h0] at h
    simp [show s.erase i=∅ from hS,h0,h]
  have np : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  let t := 1+(1-a i)/n
  have tl : 1 ≤ t := le_add_of_nonneg_right (div_nonneg (by linarith) np.le)
  have tp : 0<t := by linarith
  have ht : n*(t-1)=1-a i := by dsimp [t];field_simp
  let b := fun j => a j/t
  have b0 (j) (hj : j∈S) : 0 ≤ b j := div_nonneg (ha j (Finset.mem_of_mem_erase hj)) tp.le
  have b1 : ∑ j ∈ S,b j = (n:ℝ) := by
    dsimp [b]
    rw [← Finset.sum_div,div_eq_iff tp.ne']
    linarith
  have hp := ih S (Finset.erase_ssubset hi) b b0 b1
  let V := (∑ j ∈ S,(b j)^2)-(n:ℝ)
  let P := ∏ j ∈ S,b j
  change (n:ℝ)*(1-P) ≤ ((n:ℝ)-1)*V at hp
  have vp : 0 ≤ V := by
    have q := Finset.sum_nonneg (s:=S) (fun j _ => sq_nonneg (b j-1))
    simp only [sub_sq,mul_one,sum_add_distrib,sum_sub_distrib,← mul_sum,b1,sum_const,nsmul_eq_mul,
      show S.card=n from rfl] at q
    dsimp [V];linarith
  have low : 1-((n:ℝ)*(t-1))^2 ≤ a i*t^n := by
    have z := bern (t-1) (by linarith) n
    rw [add_sub_cancel] at z
    rw [ht]
    nlinarith only [mul_le_mul_of_nonneg_left z ha0,congrArg (fun r : ℝ => r*a i) ht]
  have high : a i*t^n ≤ 1 := by
    have z := bern (1/t-1) (by linarith [show 0≤1/t by positivity]) n
    rw [add_sub_cancel,div_pow,one_pow] at z
    rw [← le_div_iff₀ (pow_pos tp n)]
    apply le_trans _ z
    have q : 0 ≤ 1/t-1+(t-1) := by
      field_simp
      exact div_nonneg (by nlinarith [sq_nonneg (t-1)]) tp.le
    have q2 := mul_nonneg np.le q
    rw [mul_add,ht] at q2
    linarith only [q2]
  have loss : (n+1:ℝ)*(a i*t^n)*(1-P) ≤ n*t^2*V := by
    apply le_of_mul_le_mul_left _ np
    have l := mul_le_mul_of_nonneg_left hp (show 0≤(n+1:ℝ)*(a i*t^n) by positivity)
    have m : ((n:ℝ)^2-1)*(a i*t^n) ≤ (n:ℝ)^2*t^2 := by
      have t1 : 1 ≤ t^2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left (high.trans t1) (sq_nonneg (n:ℝ)),show 0≤a i*t^n by positivity]
    linarith only [l,mul_le_mul_of_nonneg_right m vp]
  have id (j) : a j=t*b j := by dsimp [b]; field_simp
  have ep : (∏ j ∈ s.erase i,a j) = t^n*P := by
    exact (prod_congr rfl (fun j _ => id j)).trans (by rw [prod_mul_distrib,prod_const])
  have es : (∑ j ∈ s.erase i,(a j)^2) = t^2*(V+n) := by
    dsimp [V]
    rw [sub_add_cancel,Finset.mul_sum]
    exact sum_congr rfl (fun j _ => by rw [id j,mul_pow])
  rw [ep,es]
  have h2 : a i=1-(n:ℝ)*(t-1) := by linarith
  have z : t^2*(V+n)+(a i)^2-((n:ℝ)+1)=t^2*V+n*(n+1)*(t-1)^2 := by rw [h2];ring
  rw [z]
  linarith only [loss,mul_le_mul_of_nonneg_left low (show 0≤(n+1:ℝ) by positivity)]

theorem ex436 {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (h : ∑ i,a i=(n:ℝ)) :
    (n:ℝ)^2 ≤ ((n:ℝ)-1)*(∑ i,(a i)^2)+n*∏ i,a i := by
  have q := vbound univ a (fun i _ => ha i) (by simpa using h)
  simp only [card_univ,Fintype.card_fin] at q
  linarith

end V34

#print axioms V34.ex436
