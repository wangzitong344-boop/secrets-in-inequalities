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

private theorem prod4 (x y z w k : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hw : 0≤w) (hk : 0≤k)
    (h : 2≤x+y+z+w) (g : 1≤x*y+y*z+z*w+w*x+x*z+y*w) :
    (k+1)^2 ≤ (1+k*x)*(1+k*y)*(1+k*z)*(1+k*w) := by
  linarith only [mul_le_mul_of_nonneg_left h hk,mul_le_mul_of_nonneg_left g (sq_nonneg k),
    show 0 ≤ k^3*(x*y*z+y*z*w+z*w*x+w*x*y)+k^4*x*y*z*w by positivity]

theorem p128_note (a b c d k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (hk : 0≤k)
    (p : 0<a+b) (q : 0<b+c) (r : 0<c+d) (s : 0<d+a) :
    (k+1)^2 ≤ (1+k*a/(b+c))*(1+k*b/(c+d))*(1+k*c/(d+a))*(1+k*d/(a+b)) := by
  let S := a+b+c+d
  have hs : 0<S := by unfold S; linarith
  have aux (x y : ℝ) (hx : 0≤x) (hy : 0<y) :
      4*S*x-4*x*y ≤ S^2*(x/y) := by
    rw [← mul_div_assoc,le_div_iff₀ hy]
    linarith only [show 0≤x*(S-2*y)^2 by positivity]
  simp only [mul_div_assoc]
  apply prod4 _ _ _ _ k (by positivity) (by positivity) (by positivity) (by positivity) hk
  · apply le_of_mul_le_mul_left _ (show 0<S^2 by positivity)
    have g := aux a (b+c) ha q
    have h := aux b (c+d) hb r
    have i := aux c (d+a) hc s
    have j := aux d (a+b) hd p
    unfold S at *
    linarith only [g,h,i,j,sq_nonneg (a-c),sq_nonneg (b-d)]
  · apply le_of_mul_le_mul_right _ (show 0 < (b+c)*(c+d)*(d+a)*(a+b) by positivity)
    have hab : a/(b+c)*(b/(c+d))*((b+c)*(c+d)*(d+a)*(a+b)) = a*b*(d+a)*(a+b) := by
      field_simp
      ring
    have hbc : b/(c+d)*(c/(d+a))*((b+c)*(c+d)*(d+a)*(a+b)) = b*c*(b+c)*(a+b) := by
      field_simp
      ring
    have hcd : c/(d+a)*(d/(a+b))*((b+c)*(c+d)*(d+a)*(a+b)) = c*d*(b+c)*(c+d) := by
      field_simp
      ring
    have hda : d/(a+b)*(a/(b+c))*((b+c)*(c+d)*(d+a)*(a+b)) = d*a*(c+d)*(d+a) := by
      field_simp
      ring
    have hac : a/(b+c)*(c/(d+a))*((b+c)*(c+d)*(d+a)*(a+b)) = a*c*(c+d)*(a+b) := by
      field_simp
      ring
    have hbd : b/(c+d)*(d/(a+b))*((b+c)*(c+d)*(d+a)*(a+b)) = b*d*(b+c)*(d+a) := by
      field_simp
      ring
    rw [one_mul,add_mul _ _ ((b+c)*(c+d)*(d+a)*(a+b)),add_mul _ _ ((b+c)*(c+d)*(d+a)*(a+b)),add_mul _ _ ((b+c)*(c+d)*(d+a)*(a+b)),add_mul _ _ ((b+c)*(c+d)*(d+a)*(a+b)),add_mul _ _ ((b+c)*(c+d)*(d+a)*(a+b)),hab,hbc,hcd,hda,hac,hbd]
    linarith only [show 0 ≤ a^2*b^2+b^2*c^2+c^2*d^2+d^2*a^2+a*b*(a-c)^2+b*c*(b-d)^2+
      c*d*(c-a)^2+d*a*(d-b)^2+a^2*b*c+b^2*c*d+c^2*d*a+d^2*a*b by positivity]






end VolOneA

#print axioms VolOneA.p128_note
