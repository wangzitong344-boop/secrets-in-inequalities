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
namespace VLast12

private theorem harmonic {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (h : ∑ i, x i = (n:ℝ)) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ (∑ i,(x i)^2) = n*(1+((n:ℝ)-1)*t^2) ∧
      (n:ℝ)*(n-1)*t^2 ≤ (1-t)*(1+(n-1)*t)*((∑ i,1/x i)-n) := by
  have hN : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have h1 : (0:ℝ)<n-1 := by linarith
  let Q := ∑ i,(x i)^2
  have hq : (n:ℝ) ≤ Q := by
    have hu := sum_nonneg (s:=univ) (fun i _ => sq_nonneg (x i-1))
    simp only [sub_sq,mul_one,sum_add_distrib,sum_sub_distrib,← mul_sum,h,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_fin] at hu
    dsimp [Q]
    linarith only [hu]
  have hq' : Q < (n:ℝ)^2 := by
    have each (i : Fin n) : (x i)^2 < (n:ℝ)*x i := by
      have hi : (univ.erase i).Nonempty := by
        rw [← card_pos,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
        omega
      have hp := sum_pos (s:=univ.erase i) (fun j _ => hx j) hi
      rw [sum_erase_eq_sub (mem_univ i),h] at hp
      rw [sq]
      exact mul_lt_mul_of_pos_right (sub_pos.mp hp) (hx i)
    have hu : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
    have hh := sum_lt_sum_of_nonempty hu (fun i _ => each i)
    rw [← mul_sum,h,← sq] at hh
    exact hh
  let t := √((Q-n)/((n:ℝ)*(n-1)))
  have ht : 0≤t := Real.sqrt_nonneg _
  have he : Q = n*(1+((n:ℝ)-1)*t^2) := by
    have hh : t^2 = (Q-n)/((n:ℝ)*(n-1)) :=
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hq) (by positivity))
    rw [eq_div_iff (by positivity)] at hh
    linarith only [hh]
  have ht1 : t<1 := by
    by_contra! hh
    have h2 : 0 ≤ t^2-1 := by nlinarith
    linarith only [hq', he, mul_nonneg (show 0≤(n:ℝ)*(n-1) by positivity) h2]
  refine ⟨t,ht,ht1,he,?_⟩
  let m := 1-t
  let M := 1+((n:ℝ)-1)*t
  have hm : 0<m := sub_pos.mpr ht1
  have bound (i : Fin n) : x i ≤ M := by
    have hu := sum_nonneg (s:=univ.erase i) (fun j _ => sq_nonneg (x j-m))
    rw [sum_erase_eq_sub (mem_univ i)] at hu
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,h,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_fin] at hu
    change (∑ i,(x i)^2) = _ at he
    rw [he] at hu
    by_contra! hh
    have hgt : 0 < (x i-M)*(x i-M+2*n*t) :=
      mul_pos (sub_pos.mpr hh) (add_pos_of_pos_of_nonneg (sub_pos.mpr hh) (by positivity))
    dsimp [m] at hu
    dsimp [M] at hgt
    linarith only [hu,hgt]
  have each (i : Fin n) :
      0 ≤ m^2*M*(1/x i) - (2*m*M+m^2) + (2*m+M)*x i - (x i)^2 := by
    apply nonneg_of_mul_nonneg_left _ (hx i)
    have hxi := hx i
    convert (show 0 ≤ (x i-m)^2*(M-x i) from mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (bound i))) using 1
    field_simp
    ring
  have hu := sum_nonneg (s:=univ) (fun i _ => each i)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,h,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin] at hu
  change (∑ i,(x i)^2) = _ at he
  rw [he] at hu
  apply le_of_mul_le_mul_left _ hm
  dsimp [m,M] at *
  linarith only [hu]

private theorem radical (u t S : ℝ) (hu : 8/5 ≤ u) (hs : 0≤S)
    (he : S^2=u^2*(1+(u^2-1)*t^2)) :
    3*(1-t)*(1+(u^2-1)*t) ≤ u*(1+(u^2-1)*t^2)+S := by
  have hS : 12*u+5*(u^2-1)*t ≤ 13*S := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [he,sq_nonneg (5*u-12*(u^2-1)*t),
      mul_nonneg (show 0 ≤ u^2-1 by nlinarith) (sq_nonneg t)]
  let A := 13*(u+3)*(u^2-1)
  let B := 39*(u^2-2)-5*(u^2-1)
  let C := 25*u-39
  have hA : 0<A := by
    have ha : 0 < u+3 := by linarith
    have hb : 0 < u^2-1 := by nlinarith
    dsimp [A]; positivity
  have hD : 0 ≤ 4*A*C-B^2 := by
    obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hu
    dsimp [A,B,C]
    ring_nf
    positivity
  have hq : 0 ≤ A*t^2-B*t+C := by
    apply nonneg_of_mul_nonneg_right _ hA
    linarith only [hD,sq_nonneg (2*A*t-B)]
  dsimp [A,B,C] at hq
  linarith only [hq,hS]

theorem prac48 {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ) (hx : ∀ i,0<x i)
    (h : ∑ i,x i = (n:ℝ)) :
    (∑ i,1/x i)+3*(n:ℝ)/√(∑ i,(x i)^2) ≥ n+3*√(n:ℝ) := by
  obtain ⟨t,ht,ht1,he,harm⟩ := harmonic (by omega) x hx h
  have hN : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0:ℝ)<n-1 := by linarith
  have hn0 : (0:ℝ)<n := by linarith
  let u := √(n:ℝ)
  let S := √(∑ i,(x i)^2)
  have hu2 : u^2=n := Real.sq_sqrt hn0.le
  have hu : 8/5 ≤ u := by nlinarith [show 0≤u from Real.sqrt_nonneg _]
  have hs2 : S^2=n*(1+((n:ℝ)-1)*t^2) := by dsimp [S]; rw [he,Real.sq_sqrt (by positivity)]
  have hs : 0<S := by dsimp [S];rw [he];positivity
  have hl := radical u t S hu hs.le (by rw [hu2];exact hs2)
  rw [hu2,mul_assoc 3] at hl
  let D := (1-t)*(1+((n:ℝ)-1)*t)
  have hd : 0<D := by dsimp [D]; have := sub_pos.mpr ht1; positivity
  have hp : 0 ≤ (∑ i,1/x i)-(n:ℝ) :=
    nonneg_of_mul_nonneg_right ((show 0 ≤ (n:ℝ)*(n-1)*t^2 by positivity).trans harm) hd
  let T := u*(1+((n:ℝ)-1)*t^2)+S
  have ht' : 0<T := lt_of_lt_of_le (show 0<3*D by positivity) hl
  have hid : (3*u-3*n/S)*T=3*(n:ℝ)*(n-1)*t^2 := by
    dsimp [T]
    field_simp
    linear_combination 3*u*hs2 + 3*S*(1+((n:ℝ)-1)*t^2)*hu2
  change (n:ℝ)+3*u ≤ (∑ i,1/x i)+3*(n:ℝ)/S
  apply le_of_mul_le_mul_right _ ht'
  have hh : 3*D ≤ T := hl
  dsimp [D] at hh
  linarith only [mul_le_mul_of_nonneg_right hh hp, harm, hid]

end VLast12

#print axioms VLast12.prac48
