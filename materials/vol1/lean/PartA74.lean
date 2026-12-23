import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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

open Real

theorem q74 (a b c m n : ℝ) (h : m^2 < 3*n^2)
    (hs : a+b+c=m) (hp : a^2+b^2+c^2=n^2) :
    |a^2*b+b^2*c+c^2*a-m^3/9| ≤ 2/9*sqrt ((3*n^2-m^2)/2)^3 := by
  let R := sqrt ((3*n^2-m^2)/2)
  have hr : R^2=(3*n^2-m^2)/2 := sq_sqrt (by linarith)
  let x := a-m/3
  let y := b-m/3
  have hc : c= -x-y+m/3 := by unfold x y; linarith
  have he : R^2=3*(x^2+x*y+y^2) := by
    rw [hc] at hp
    unfold x y at *
    linarith only [hp,hr]
  have ht : a^2*b+b^2*c+c^2*a-m^3/9=x^3+3*x^2*y-y^3 := by rw [hc]; unfold x y; ring
  rw [ht]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,show (R^3)^2=(R^2)^3 by ring,he]
  linear_combination (1/3)*sq_nonneg (x^3-3*x^2*y-6*x*y^2-y^3)

theorem q74_eq (m n : ℝ) (h : m^2 < 3*n^2) (s : ℝ) (he : s^2=1) :
    ∃ a b c : ℝ, a+b+c=m ∧ a^2+b^2+c^2=n^2 ∧
      a^2*b+b^2*c+c^2*a=m^3/9+s*(2/9*sqrt ((3*n^2-m^2)/2)^3) := by
  let R := sqrt ((3*n^2-m^2)/2)
  have hr : R^2=(3*n^2-m^2)/2 := sq_sqrt (by linarith)
  let x := 2*cos (2*π/9)
  have hx : x^3-3*x+1=0 := by
    have g := cos_three_mul (2*π/9)
    rw [show 3*(2*π/9)=π-π/3 by ring,cos_pi_sub,cos_pi_div_three] at g
    unfold x
    linarith only [g]
  let y := x^2-2
  let t := s*R/3
  have ht : t^2=(3*n^2-m^2)/18 := by unfold t; rw [div_pow,mul_pow,he,hr]; ring
  have hu : 6*t^3 = s*(2/9*R^3) := by unfold t; rw [div_pow,mul_pow,pow_succ s,he]; ring
  refine ⟨m/3+t*x,m/3+t*y,m/3-t*(x+y),by ring,?_,?_⟩
  · unfold y
    linear_combination t^2*(2*x+2)*hx+6*ht
  · rw [← hu]
    unfold y
    linear_combination t^3*(-x^3+6*x+2)*hx


end VolOneA

#print axioms VolOneA.q74
#print axioms VolOneA.q74_eq
