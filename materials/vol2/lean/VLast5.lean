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
namespace VLast5

private theorem posPair (a b m : ℝ) (ha : 0<a) (hb : 0<b) (hm : 0<m) (h : m^2=a*b) :
    1/m^2 ≤ 1/(a*(1+b))+1/(b*(1+a)) ∨
    2/(m+m^2) ≤ 1/(a*(1+b))+1/(b*(1+a)) := by
  have he : 1/(a*(1+b))+1/(b*(1+a)) = (a+b+2*m^2)/(m^2*(1+(a+b)+m^2)) := by
    rw [h]
    field_simp
    ring
  rw [he]
  rcases le_total 1 m with hh|hh
  · left
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (sq_nonneg m) (show 0≤m^2-1 by nlinarith)]
  · right
    have h1 : 2*m ≤ a+b := by nlinarith [sq_nonneg (a-b)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : 0 ≤ m*(1-m)*(a+b-2*m) :=
      mul_nonneg (mul_nonneg hm.le (sub_nonneg.mpr hh)) (sub_nonneg.mpr h1)
    linarith only [h2]

private theorem mixed (m n : ℝ) (hm : 0<m) (hn : 0<n) :
    16/(1+8*m*n) ≤ 1/m^2+2/(n+n^2) := by
  have h : 0 ≤ m^2+n+8*m*n^2-6*m*n := by
    rcases le_total n 1 with h|h
    · linarith only [sq_nonneg (m-n*(3-4*n)),
        mul_nonneg (mul_nonneg hn.le (sub_nonneg.mpr h)) (sq_nonneg (1-4*n))]
    · linarith only [sq_nonneg m,hn,mul_nonneg (show 0 ≤ m*n by positivity)
        (show 0 ≤ 8*n-6 by linarith)]
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h,sq_nonneg (m-n),show 0 ≤ m*n*(m-n)^2 by positivity,
    show 0 ≤ m*n*(m-1)^2 by positivity]

private theorem both (m n : ℝ) (hm : 0<m) (hn : 0<n) :
    16/(1+8*m*n) ≤ 2/(m+m^2)+2/(n+n^2) := by
  let u := √(m*n)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have h : u^2=m*n := Real.sq_sqrt (by positivity)
  have h1 : 2*u ≤ m+n := by nlinarith [sq_nonneg (m-n)]
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h1,show 0 ≤ (1+8*m*n)*(m-n)^2 by positivity,
    show 0 ≤ u*(u+1)*(2*u-1)^2 by positivity,
    congrArg (fun x : ℝ => (8*(m*n+u^2)-6)*x) h]

theorem ex5412 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    1/(a*(1+b))+1/(b*(1+a))+1/(c*(1+d))+1/(d*(1+c)) ≥ 16/(1+8*√(a*b*c*d)) := by
  let m := √(a*b)
  let n := √(c*d)
  have hm : 0<m := by dsimp [m]; positivity
  have hn : 0<n := by dsimp [n]; positivity
  have h : √(a*b*c*d) = m*n := by
    dsimp [m,n]
    rw [mul_assoc (a*b), Real.sqrt_mul (by positivity)]
  rw [h,← mul_assoc,add_assoc (1/(a*(1+b))+1/(b*(1+a)))]
  rcases posPair a b m ha hb hm (Real.sq_sqrt (by positivity)) with h1|h1 <;>
    rcases posPair c d n hc hd hn (Real.sq_sqrt (by positivity)) with h2|h2
  · apply le_trans _ (add_le_add h1 h2)
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [sq_nonneg m,sq_nonneg n,show 0 ≤ m*n*(m-n)^2 by positivity]
  · exact (mixed m n hm hn).trans (add_le_add h1 h2)
  · have h3 := mixed n m hn hm
    rw [show 8*n*m=8*m*n by ring, add_comm (1/n^2)] at h3
    exact h3.trans (add_le_add h1 h2)
  · exact (both m n hm hn).trans (add_le_add h1 h2)

end VLast5

#print axioms VLast5.ex5412
