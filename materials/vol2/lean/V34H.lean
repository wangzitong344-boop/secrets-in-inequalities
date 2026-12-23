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
theorem ex323 {n : ℕ} (hn : 0<n) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, a i < (n:ℝ)^2+1) (h : ∑ i,a i=(n:ℝ)^3) :
    ∑ i, Real.sqrt (((n:ℝ)^2+1)/a i-1) ≤ 1 := by
  have eq (i) : a i*(1+(Real.sqrt (((n:ℝ)^2+1)/a i-1))^2)=(n:ℝ)^2+1 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr ((one_le_div (ha i)).mpr (hb i).le)),add_sub_cancel, mul_div_cancel₀ _ (ha i).ne']
  by_cases h1 : n=1
  · subst n
    simp only [Fin.sum_univ_one] at h ⊢
    rw [h]
    norm_num
  by_cases h2 : n=2
  · subst n
    simp only [Fin.sum_univ_two] at h ⊢
    let x := Real.sqrt ((((2:ℕ):ℝ)^2+1) / a 0-1)
    let y := Real.sqrt ((((2:ℕ):ℝ)^2+1) / a 1-1)
    have p : a 0*(1+x^2)=5 := by dsimp [x];convert eq 0 using 1;norm_num
    have q : a 1*(1+y^2)=5 := by dsimp [y];convert eq 1 using 1;norm_num
    norm_num at h
    have j : 3*(x^2+y^2)+8*(x*y)^2=2 := by
      linear_combination (1+y^2)*p + (1+x^2)*q - (1+x^2)*(1+y^2)*h
    have m : x*y ≤ 1/4 := by
      by_contra! hh
      nlinarith [sq_nonneg (x-y)]
    change x+y ≤ 1
    nlinarith [mul_nonneg (show 0 ≤ 1-4*x*y by linarith) (show 0 ≤ 1-2*x*y by linarith)]
  have N : 3 ≤ (n:ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
  have P : 0 < (n:ℝ) := by positivity
  let x := fun i => Real.sqrt (((n:ℝ)^2+1)/a i-1)
  have aux (i) : 2*(n:ℝ)^3*x i ≤ 2*(n:ℝ)^2 + ((n:ℝ)^2+1)*((n:ℝ)^2-a i) := by
    have e : a i*(1+x i^2)=(n:ℝ)^2+1 := eq i
    have Z := sum_le_sum (s:=univ.erase i) (fun j _ => (hb j).le)
    rw [sum_erase_eq_sub (mem_univ i),sum_erase_eq_sub (mem_univ i),h] at Z
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at Z
    have Y : (n:ℝ)^2+1≤2*a i := by nlinarith
    have X : x i ≤ 1 := by
      by_contra! hh
      nlinarith only [Y,e,mul_lt_mul_of_pos_left (show 1 < x i^2 by nlinarith) (ha i)]
    have G : 0 ≤ (n:ℝ)^2-1-2*n*x i := by nlinarith
    have E := mul_nonneg (sq_nonneg ((n:ℝ)*x i-1)) G
    apply le_of_mul_le_mul_right _ (show 0 < 1+x i^2 by positivity)
    nlinarith only [E,congrArg (fun z : ℝ => ((n:ℝ)^2+1)*z) e]
  have W := sum_le_sum (s:=univ) (fun i _ => aux i)
  simp only [sum_add_distrib, ← mul_sum,sum_sub_distrib,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at W
  change ∑ i,x i ≤ 1
  apply le_of_mul_le_mul_left _ (show 0 < 2*(n:ℝ)^3 by positivity)
  linarith only [W]

end V34

#print axioms V34.ex323
