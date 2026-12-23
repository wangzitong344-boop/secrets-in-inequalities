import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace V34
theorem ex339 {n : ℕ} (hn : 0<n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hp : ∑ i, a i = ∑ i, 1/a i) : ∑ i, 1/((n:ℝ)-1+a i) ≤ 1 := by
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let k := (n:ℝ)-1
  have kp : 0 ≤ k := by dsimp [k]; linarith
  let x := fun i => 1/(k+a i)
  let b := fun i => a i*x i
  have xp (i) : 0 < x i := div_pos zero_lt_one (add_pos_of_nonneg_of_pos kp (ha i))
  have bp (i) : 0 < b i := mul_pos (ha i) (xp i)
  have be (i) : b i = 1-k*x i := by
    dsimp [b,x]
    have d := add_pos_of_nonneg_of_pos kp (ha i)
    field_simp
  have hs : ∑ i, b i = n-k*∑ i, x i := by
    simp only [be,sum_sub_distrib, ← mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rcases kp.eq_or_lt with h|h
  · have hn1 : (n:ℝ)=1 := by dsimp [k] at h;linarith
    have nb : n=1 := by exact_mod_cast hn1
    subst n
    simp only [Fin.sum_univ_one] at hp
    have p := ha 0
    rw [eq_div_iff p.ne'] at hp
    have he : a 0 = 1 := by nlinarith
    simp [he]
  by_contra! ht
  change 1 < ∑ i, x i at ht
  have lb : ∑ i, b i < 1 := by
    rw [hs]
    have e : k=(n:ℝ)-1 := rfl
    nlinarith only [e,mul_lt_mul_of_pos_left ht h]
  have aux (i : Fin n) : k*a i < b i*(∑ j,1/b j)-1 := by
    have bound (j) : 2*x i-b j ≤ (x i)^2*(1/b j) := by
      rw [← mul_div_assoc ((x i)^2) 1 (b j),le_div_iff₀ (bp j)]
      nlinarith [sq_nonneg (x i-b j)]
    have z := sum_le_sum (fun j (_ : j ∈ (univ.erase i)) => bound j)
    rw [sum_erase_eq_sub (mem_univ i),sum_erase_eq_sub (mem_univ i)] at z
    simp only [sum_sub_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← mul_sum] at z
    have c : k < x i*((∑ j,1/b j)-1/b i) := by
      apply lt_of_mul_lt_mul_left _ (xp i).le
      have e : k=(n:ℝ)-1 := rfl
      nlinarith only [z,lb,be i,congrArg (fun q => q*x i) e]
    have d := mul_lt_mul_of_pos_right c (ha i)
    have e : b i*(1/b i)=1 := by field_simp [(bp i).ne']
    rw [show b i=a i*x i from rfl] at e ⊢
    linarith only [d,e]
  have nu : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  have bad := sum_lt_sum_of_nonempty nu (fun i _ => aux i)
  simp only [sum_sub_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← mul_sum,← sum_mul,hp] at bad
  have eq (i) : 1/b i = 1+k*(1/a i) := by
    dsimp [b,x]
    have d := add_pos_of_nonneg_of_pos kp (ha i)
    have e := ha i
    field_simp
    <;> ring
  have es : (∑ i, 1/b i) = n+k*∑ i,1/a i := by
    simp only [eq,sum_add_distrib, ← mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have q := mul_lt_mul_of_pos_right lb (sum_pos (fun i _ => one_div_pos.mpr (bp i)) nu)
  linarith only [q,es,bad]
end V34

#print axioms V34.ex339
