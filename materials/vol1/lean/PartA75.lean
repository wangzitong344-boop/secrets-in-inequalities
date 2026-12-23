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

theorem q75 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : (a+b+c)*(1/a+1/b+1/c)=13) :
    |(a^3+b^3+c^3)/(a*b*c)-11| ≤ 2*Real.sqrt 3 := by
  let S := a+b+c
  let T := a*b+b*c+c*a
  let P := a*b*c
  have hp : 0 < P := by unfold P; positivity
  have h : S*T=13*P := by unfold S T P; field_simp at hs; linarith
  have e : a^3+b^3+c^3-11*P=S^3-47*P := by
    unfold S T P at *
    linear_combination -3*h
  have k : 0 ≤ 94*P^2-S^3*P-T^3 := by
    have eq : 4*(94*P^2-S^3*P-T^3) =
        ((a-b)*(b-c)*(c-a))^2-(S*T-13*P)*(S*T+31*P) := by unfold S T P; ring
    rw [h] at eq
    linarith only [eq,sq_nonneg ((a-b)*(b-c)*(c-a))]
  have d : 0 ≤ 12*P^2-(S^3-47*P)^2 := by
    apply le_of_mul_le_mul_right _ hp
    have h3 : S^3*T^3=(13*P)^3 := by rw [← mul_pow,h]
    linarith only [h3,mul_nonneg (show 0 ≤ S^3 by unfold S; positivity) k]
  change |(a^3+b^3+c^3)/P-11| ≤ _
  rw [div_sub' hp.ne',mul_comm P 11,e,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  linarith only [d]

theorem q75_eq (s : ℝ) (he : s^2=1) :
    ∃ a b c : ℝ, 0<a ∧ 0<b ∧ 0<c ∧ (a+b+c)*(1/a+1/b+1/c)=13 ∧
      (a^3+b^3+c^3)/(a*b*c)=11+s*2*Real.sqrt 3 := by
  let x := 2-s*Real.sqrt 3
  have hx : x^2-4*x+1=0 := by
    have h : (s*Real.sqrt 3)^2=3 := by rw [mul_pow,he,Real.sq_sqrt (by norm_num),one_mul]
    unfold x; linarith only [h]
  have hp : 0 < x := by nlinarith [sq_nonneg x]
  refine ⟨x,x,1,hp,hp,by norm_num,?_,?_⟩
  · field_simp; linarith only [hx]
  · rw [show 11+s*2*Real.sqrt 3=15-2*x by unfold x; ring, div_eq_iff (by positivity)]
    linear_combination (4*x+1)*hx
end VolOneA

#print axioms VolOneA.q75
#print axioms VolOneA.q75_eq
