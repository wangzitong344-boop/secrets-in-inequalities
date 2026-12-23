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
namespace VLast1

theorem ex5410 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    (1+a^3)*(1+b^3)*(1+c^3)*(1+d^3)/((1+a^2)*(1+b^2)*(1+c^2)*(1+d^2))
      ≥ (1+a*b*c*d)/2 := by
  let F := fun x : ℝ => (1+x^3)/(1+x^2)
  have hs (x : ℝ) (hx : 0≤x) : (1+x^4)/2 ≤ (F x ^ 2)^2 := by
    have hy : 0 ≤ x^2-x+1 := by nlinarith [sq_nonneg (x-1/2)]
    have h : x^2-x+1 ≤ F x ^ 2 := by
      dsimp [F]
      rw [div_pow, le_div_iff₀ (by positivity)]
      linarith only [show 0 ≤ x*(x-1)^2*(x^2-x+1) by positivity]
    calc
      _ ≤ (x^2-x+1)^2 := by linarith only [show 0 ≤ ((x-1)^2)^2 by positivity]
      _ ≤ _ := pow_le_pow_left₀ hy h _
  have hp (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
      (1+(x*y)^2)/2 ≤ (F x * F y)^2 := by
    apply le_of_sq_le_sq _ (sq_nonneg _)
    calc
      _ ≤ ((1+x^4)/2)*((1+y^4)/2) := by linarith only [sq_nonneg (x^2-y^2)]
      _ ≤ (F x ^ 2)^2*(F y ^ 2)^2 :=
        mul_le_mul (hs x hx) (hs y hy) (by positivity) (by positivity)
      _ = _ := by ring
  have hh : (1+a*b*c*d)/2 ≤ F a * F b * (F c * F d) := by
    apply le_of_sq_le_sq _ (by dsimp [F]; positivity)
    calc
      _ ≤ ((1+(a*b)^2)/2)*((1+(c*d)^2)/2) := by linarith only [sq_nonneg (a*b-c*d)]
      _ ≤ (F a * F b)^2*(F c * F d)^2 :=
        mul_le_mul (hp a b ha hb) (hp c d hc hd) (by positivity) (by positivity)
      _ = _ := by ring
  change (1+a*b*c*d)/2 ≤ _
  convert hh using 1
  dsimp [F]
  field_simp <;> ring

end VLast1

#print axioms VLast1.ex5410
