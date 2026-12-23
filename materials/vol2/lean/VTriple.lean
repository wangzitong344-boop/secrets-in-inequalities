import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace Rev
private noncomputable def D (M a b : ℝ) := (1/(a*b)-M)*(a-b)^2
private theorem symD (M a b : ℝ) : D M a b = D M b a := by
  unfold D
  rw [mul_comm a b]
  ring
private theorem sortedD (a b c R : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : c≤b) (u : b≤a) (l : a^2+b^2+c^2≤R) :
    0≤D (2*√2/R) a b+D (2*√2/R) a c+D (2*√2/R) b c := by
  have hR : 0<R := lt_of_lt_of_le (by positivity) l
  have p : 4/(a*(b+c)) ≤ 1/(a*b)+1/(a*c) := by
    field_simp
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_nonneg (sq_nonneg a) (sq_nonneg (b-c))]
  have v : 2*(2*√2/R) ≤ 4/(a*(b+c)) := by
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have t := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    linarith only [l,sq_nonneg (b-c),sq_nonneg (b+c-√2*a),show (√2)^2*a^2=2*a^2 by rw [t]]
  have y : 1/(a*b) ≤ 1/(a*c) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have z : 1/(a*c) ≤ 1/(b*c) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have s : 0 ≤ (a-c)^2-(a-b)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr u)]
  unfold D
  linarith only [mul_nonneg (show 0 ≤ 1/(a*b)+1/(a*c)-2*(2*√2/R) by linarith) (sq_nonneg (a-b)),
    mul_nonneg (show 0≤1/(a*c)-2*√2/R by linarith) s,
    mul_nonneg (show 0≤1/(b*c)-2*√2/R by linarith) (sq_nonneg (b-c))]
private theorem aggregate {n : ℕ} (hn : 3≤n) (F : Fin n → Fin n → ℝ)
    (sym : ∀ i j, F i j=F j i) (diag : ∀ i, F i i=0)
    (tr : ∀ i j k, i≠j → i≠k → j≠k → 0≤F i j+F i k+F j k) : 0≤∑ i, ∑ j, F i j := by
  let A (i : Fin n) := ∑ j, F i j
  have row (i j : Fin n) : 4*F i j+(if j=i then 2*A i else 0) ≤ (n:ℝ)*F i j+A i+A j := by
    by_cases e : i=j
    · subst j; rw [diag,if_pos rfl];linarith
    have u (k : Fin n) : (if k=i then 2*F i j else 0)+(if k=j then 2*F i j else 0)
        ≤ F i j+F i k+F j k := by
      by_cases l : k=i
      · subst k;rw [if_pos rfl,if_neg e,diag,sym j i];linarith
      by_cases m : k=j
      · subst k;rw [if_neg l,if_pos rfl,diag];linarith
      rw [if_neg l,if_neg m,zero_add]
      exact tr i j k e (Ne.symm l) (Ne.symm m)
    have q := sum_le_sum (s:=univ) (fun k _ => u k)
    rw [if_neg (Ne.symm e)]
    simp [sum_add_distrib] at q
    unfold A
    linarith only [q]
  have r (i : Fin n) : 6*A i ≤ (n:ℝ)*A i+(n:ℝ)*A i+∑ j,A j := by
    have g := sum_le_sum (s:=univ) (fun j _ => row i j)
    simp [sum_add_distrib,←mul_sum] at g
    unfold A at *
    linarith only [g]
  have v := sum_le_sum (s:=univ) (fun i _ => r i)
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  have pn : 3≤(n:ℝ) := by exact_mod_cast hn
  change 0≤∑ i,A i
  apply nonneg_of_mul_nonneg_left _ (show 0<3*(n:ℝ)-6 by linarith)
  linarith only [v]
theorem ex1313 {n : ℕ} (hn : 3≤n) (a : Fin n → ℝ) (ha : ∀ i, 0<a i)
    (hs : ∑ i,a i=(n:ℝ)) :
    (n:ℝ)+2*√2 ≤ (∑ i,1/a i)+2*√2*n/(∑ i,a i^2) := by
  let R := ∑ i,a i^2
  have pn : 3≤(n:ℝ) := by exact_mod_cast hn
  have hR : 0<R := by
    let i : Fin n := ⟨0,by omega⟩
    exact lt_of_lt_of_le (pow_pos (ha i) 2) (single_le_sum (f:=fun j=>a j^2) (fun j _ => sq_nonneg _) (mem_univ i))
  let M := 2*√2/R
  have g : 0 ≤ ∑ i,∑ j,D M (a i) (a j) := by
    apply aggregate hn (fun i j => D M (a i) (a j)) (fun _ _ => symD _ _ _) (by intro i; simp [D])
    intro i j k e f l
    have q : a i^2+a j^2+a k^2≤R := by
      have v : ∑ t ∈ ({i,j,k} : Finset (Fin n)),a t^2 ≤ ∑ t, a t^2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _ => sq_nonneg _)
      simpa [R,e,f,l,add_assoc] using v
    unfold M
    have s := symD (2*√2/R) (a i) (a j)
    have t := symD (2*√2/R) (a i) (a k)
    have w := symD (2*√2/R) (a j) (a k)
    rcases le_total (a j) (a i) with h|h
    · rcases le_total (a k) (a j) with v|v
      · exact sortedD _ _ _ _ (ha i) (ha j) (ha k) v h q
      rcases le_total (a k) (a i) with u|u
      · linarith only [s,t,w,sortedD _ _ _ R (ha i) (ha k) (ha j) v u (by linarith)]
      linarith only [s,t,w,sortedD _ _ _ R (ha k) (ha i) (ha j) h u (by linarith)]
    rcases le_total (a k) (a i) with v|v
    · linarith only [s,t,w,sortedD _ _ _ R (ha j) (ha i) (ha k) v h (by linarith)]
    rcases le_total (a k) (a j) with u|u
    · linarith only [s,t,w,sortedD _ _ _ R (ha j) (ha k) (ha i) v u (by linarith)]
    linarith only [s,t,w,sortedD _ _ _ R (ha k) (ha j) (ha i) h u (by linarith)]
  have eq (i j : Fin n) : D M (a i) (a j) =
      a i*(1/a j)+(1/a i)*a j-2-M*(a i^2+a j^2-2*(a i*a j)) := by
    have pi := ha i
    have := ha j
    unfold D;field_simp;ring
  simp only [eq,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,hs] at g
  have v : M*(∑ i, a i^2)=2*√2 := div_mul_cancel₀ _ hR.ne'
  rw [show 2*√2*n/(∑ i,a i^2)=M*n by unfold M R; ring]
  apply le_of_mul_le_mul_left _ (show 0<(n:ℝ) by linarith)
  linarith only [g,congrArg (fun x : ℝ => x*n) v]
end Rev

#print axioms Rev.ex1313
