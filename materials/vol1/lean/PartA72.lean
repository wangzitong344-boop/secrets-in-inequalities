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

private theorem q72aux (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z=1) (h : z ≤ x) (i : z ≤ y) :
    2 ≤ Real.sqrt (x+y^2)+Real.sqrt (y+z^2)+Real.sqrt (z+x^2) := by
  have H : x+y+Real.sqrt (z+y^2) ≤ Real.sqrt (x+y^2)+Real.sqrt (y+z^2) := by
    have I : (x+y)*Real.sqrt (z+y^2) ≤ Real.sqrt (x+y^2)*Real.sqrt (y+z^2) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have he : (x+y^2)*(y+z^2)-(x+y)^2*(z+y^2)=x*(y-z)*(x-z) := by
        rw [show z=1-x-y by linarith]; ring
      linarith only [he,show 0 ≤ x*(y-z)*(x-z) from mul_nonneg (mul_nonneg hx (sub_nonneg.mpr i)) (sub_nonneg.mpr h)]
    apply le_of_sq_le_sq _ (by positivity)
    have hh : x+y^2+(y+z^2)=(x+y)^2+(z+y^2) := by rw [show z=1-x-y by linarith]; ring
    linarith only [I,hh,Real.sq_sqrt (show 0 ≤ z+y^2 by positivity),Real.sq_sqrt (show 0 ≤ y+z^2 by positivity),
      Real.sq_sqrt (show 0 ≤ x+y^2 by positivity)]
  have K : 1+z ≤ Real.sqrt (z+y^2)+Real.sqrt (z+x^2) := by
    have J : z+x*y ≤ Real.sqrt (z+y^2)*Real.sqrt (z+x^2) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      linarith only [show 0 ≤ z*(x-y)^2 by positivity]
    apply le_of_sq_le_sq _ (by positivity)
    have hh : (1+z)^2 = 4*z+(x+y)^2 := by rw [show x+y=1-z by linarith]; ring
    linarith only [hh,J,Real.sq_sqrt (show 0 ≤ z+y^2 by positivity),Real.sq_sqrt (show 0 ≤ z+x^2 by positivity)]
  linarith only [H,K,hs]

theorem q72 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : x+y+z=1) :
    2 ≤ Real.sqrt (x+y^2)+Real.sqrt (y+z^2)+Real.sqrt (z+x^2) := by
  rcases le_total z x with h | h
  · rcases le_total z y with i | i
    · exact q72aux x y z hx hy hz hs h i
    · linarith only [q72aux z x y hz hx hy (by linarith) i (i.trans h)]
  · rcases le_total x y with i | i
    · linarith only [q72aux y z x hy hz hx (by linarith) i h]
    · linarith only [q72aux z x y hz hx hy (by linarith) (i.trans h) i]

#print axioms VolOneA.q72
