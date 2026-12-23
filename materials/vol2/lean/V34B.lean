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
theorem ex413 {n : ℕ} (hn : 0<n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hp : ∏ i, a i = 1) (k : ℝ) (hk : (n:ℝ)-1 ≤ k) :
    ∑ i, 1/(k+a i) ≤ (n:ℝ)/(k+1) := by
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have kp : 0 ≤ k := by linarith
  have k1 : 0 < k+1 := by linarith
  have N : 0 < (n:ℝ) := by linarith
  let x := fun i => 1/(k+a i)
  let b := fun i => a i*x i
  have xp (i) : 0 < x i := div_pos zero_lt_one (add_pos_of_nonneg_of_pos kp (ha i))
  have bp (i) : 0 < b i := mul_pos (ha i) (xp i)
  have be (i) : b i = 1-k*x i := by
    dsimp [b,x]
    have d := add_pos_of_nonneg_of_pos kp (ha i)
    field_simp
    <;> ring
  have hs : ∑ i, b i = n-k*∑ i, x i := by
    simp only [be,sum_sub_distrib, ← mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have logid : ∑ i, Real.log (b i) = ∑ i, Real.log (x i) := by
    simp only [b,Real.log_mul (ha _).ne' (xp _).ne',sum_add_distrib]
    rw [← Real.log_prod _ _ (fun i _ => (ha i).ne'),hp,Real.log_one,zero_add]
  rcases kp.eq_or_lt with h|h
  · have hn1 : (n:ℝ)=1 := by linarith
    have nb : n=1 := by exact_mod_cast hn1
    subst n
    simp only [Fin.prod_univ_one] at hp
    simp [hp]
  by_contra! ht
  change (n:ℝ)/(k+1) < ∑ i, x i at ht
  let d := k+1-(n:ℝ)
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have lb : (k+1)*∑ i, b i < n := by
    rw [hs]
    nlinarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ k1).mp ht) h]
  have aux (i : Fin n) : (k+1)*(∑ j, Real.log (b j)) - n*Real.log (b i) - n*k*Real.log (x i) < 0 := by
    let L := fun j => Real.log (b j)-Real.log (x i)
    let R := fun j => b j/x i-1
    have bound (j) : L j ≤ R j := by
      dsimp [L,R]
      rw [← Real.log_div (bp j).ne' (xp i).ne']
      exact Real.log_le_sub_one_of_pos (div_pos (bp j) (xp i))
    have z := add_le_add
      (mul_le_mul_of_nonneg_left (sum_le_sum (fun j (_ : j ∈ (univ.erase i)) => bound j)) N.le)
      (mul_le_mul_of_nonneg_left (sum_le_sum (fun j (_ : j ∈ univ) => bound j)) hd)
    rw [sum_erase_eq_sub (mem_univ i),sum_erase_eq_sub (mem_univ i)] at z
    dsimp [L,R,d] at z
    simp only [sum_sub_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← Finset.sum_div] at z
    have e : (k+1)*((∑ j,b j)/x i) - n*(b i/x i) < n*k := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div,div_lt_iff₀ (xp i), be]
      linarith
    linarith only [z,e]
  have nu : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  have bad := sum_lt_sum_of_nonempty nu (fun i _ => aux i)
  simp only [sum_sub_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_zero,← mul_sum,logid] at bad
  linarith only [bad]

theorem ex316 {n : ℕ} (hn : 0<n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hp : ∏ i, a i = 1) : ∑ i, 1/((n:ℝ)-1+a i) ≤ 1 := by
  have N : 0 < (n:ℝ) := by positivity
  simpa [sub_add_cancel,div_self N.ne'] using ex413 hn a ha hp (n-1) (le_refl _)

end V34

#print axioms V34.ex413
#print axioms V34.ex316
