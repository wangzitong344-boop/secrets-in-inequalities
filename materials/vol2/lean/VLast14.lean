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
namespace VLast14

private theorem moments {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    ∃ m M : ℝ, m ≤ M ∧ (∑ i,x i) = ((n:ℝ)-1)*m+M ∧
      (∑ i,(x i)^2) = ((n:ℝ)-1)*m^2+M^2 ∧ ∀ i,x i ≤ M := by
  have hN : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have h1 : (0:ℝ)<n-1 := by linarith
  let u := (∑ i,x i)/(n:ℝ)
  have hs : (∑ i,x i) = n*u := by dsimp [u]; field_simp
  let Q := ∑ i,(x i)^2
  have hq : (n:ℝ)*u^2 ≤ Q := by
    have hu := sum_nonneg (s:=univ) (fun i _ => sq_nonneg (x i-u))
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,hs,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_fin] at hu
    dsimp [Q]
    linarith only [hu]
  let t := √((Q-n*u^2)/((n:ℝ)*(n-1)))
  have ht : 0≤t := Real.sqrt_nonneg _
  have he : (∑ i,(x i)^2) = n*(u^2+((n:ℝ)-1)*t^2) := by
    have hh : t^2 = (Q-n*u^2)/((n:ℝ)*(n-1)) :=
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hq) (by positivity))
    rw [eq_div_iff (by positivity)] at hh
    dsimp [Q] at hh
    linarith only [hh]
  let m := u-t
  let M := u+((n:ℝ)-1)*t
  refine ⟨m,M,?_,?_,?_,?_⟩
  · dsimp [m,M];linarith only [mul_nonneg hn0.le ht]
  · dsimp [m,M];linarith only [hs]
  · dsimp [m,M];linarith only [he]
  intro i
  have hu := sum_nonneg (s:=univ.erase i) (fun j _ => sq_nonneg (x j-m))
  rw [sum_erase_eq_sub (mem_univ i)] at hu
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,hs,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin] at hu
  rw [he] at hu
  by_contra! hh
  have hgt : 0 < (x i-M)*(x i-M+2*n*t) :=
    mul_pos (sub_pos.mpr hh) (add_pos_of_pos_of_nonneg (sub_pos.mpr hh) (by positivity))
  dsimp [m] at hu
  dsimp [M] at hgt
  linarith only [hu,hgt]

private theorem two (N p m M : ℝ) (hp : 0<p) (hp2 : p^2=N-1)
    (he : ((N-1)*m^2+M^2)*(N+p)^2=N*(N-1)) :
    (N-1)*(1-M)+(1-m) ≤ (N+p)*(1-m)*(1-M) := by
  have hn : 0<N := by nlinarith
  apply le_of_mul_le_mul_left _ (show 0<2*p*(N+p) by positivity)
  rw [show N=p^2+1 by linarith] at he ⊢
  linarith only [he,sq_nonneg (p*(p-(p^2+1+p)*m)+p-(p^2+1+p)*M)]

theorem prac410 {n : ℕ} (x : Fin n → ℝ) (_hx : ∀ i,0 ≤ x i)
    (h : (∑ i,(x i)^2) = (n:ℝ)*(n-1)/((n:ℝ)+√((n:ℝ)-1))^2) :
    ∑ i,1/(1-x i) ≤ (n:ℝ)+√((n:ℝ)-1) := by
  by_cases hn : 2 ≤ n
  swap
  · rcases (show n=0 ∨ n=1 by omega) with he|he
    · subst n; simp
    · subst n
      simp at h
      simp [h]
  have hN : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have h1 : (0:ℝ)<n-1 := by linarith
  let p := √((n:ℝ)-1)
  have hp : 0<p := by dsimp [p]; positivity
  have hp2 : p^2=(n:ℝ)-1 := Real.sq_sqrt h1.le
  obtain ⟨m,M,hm,hs,hq,hM⟩ := moments hn x
  rw [hq] at h
  have hlt : M<1 := by
    have hh : ((n:ℝ)-1)*m^2+M^2 < 1 := by
      rw [h,div_lt_iff₀ (by positivity)]
      change (n:ℝ)*(n-1) < 1*(n+p)^2
      nlinarith [mul_pos hn0 hp]
    nlinarith only [hh,mul_nonneg h1.le (sq_nonneg m)]
  have hmp : 0 < 1-m := by linarith
  have hMp : 0 < 1-M := sub_pos.mpr hlt
  have hi (i : Fin n) :
      (1-m)^2*(1-M)*(1/(1-x i)) ≤
        (x i)^2+(1-2*m-M)*x i+ (1-m)^2+2*(1-m)*(1-M)-(2*(1-m)+(1-M))+1 := by
    have hui := (hM i).trans_lt hlt
    have hxi := sub_pos.mpr hui
    apply le_of_mul_le_mul_right _ hxi
    rw [mul_assoc ((1-m)^2*(1-M)),one_div,inv_mul_cancel₀ hxi.ne',mul_one]
    linarith only [mul_nonneg (sq_nonneg (x i-m)) (sub_nonneg.mpr (hM i))]
  have hu := sum_le_sum (s:=univ) (fun i _ => hi i)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,hs,hq,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin] at hu
  have hb := two n p m M hp hp2 ((eq_div_iff (by positivity)).mp h)
  change (∑ i,1/(1-x i)) ≤ (n:ℝ)+p
  apply le_of_mul_le_mul_left _ (show 0 < (1-m)^2*(1-M) by positivity)
  linarith only [hu,mul_le_mul_of_nonneg_left hb hmp.le]

end VLast14

#print axioms VLast14.prac410
