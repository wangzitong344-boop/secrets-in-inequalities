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
theorem ex322 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a*b+b*c+c*a=3) :
    6 ≤ Real.sqrt (a+3)+Real.sqrt (b+3)+Real.sqrt (c+3) := by
  let x := Real.sqrt (a+3)
  let y := Real.sqrt (b+3)
  let z := Real.sqrt (c+3)
  have hx : x^2=a+3 := Real.sq_sqrt (by positivity)
  have hy : y^2=b+3 := Real.sq_sqrt (by positivity)
  have hz : z^2=c+3 := Real.sq_sqrt (by positivity)
  have u : 3/2<x := by nlinarith [show 0≤x from Real.sqrt_nonneg _]
  have v : 3/2<y := by nlinarith [show 0≤y from Real.sqrt_nonneg _]
  have w : 3/2<z := by nlinarith [show 0≤z from Real.sqrt_nonneg _]
  by_contra! H
  change x+y+z < 6 at H
  have aux (a x : ℝ) (h : x^2=a+3) (p : 3/2<x) (q : x<3) :
      (x-2)^2 < 1 ∧ 9*(x-2)^2 ≤ (a-1)^2 := by
    constructor
    · nlinarith
    · rw [show a-1=(x-2)*(x+2) by linarith,mul_pow]
      nlinarith only [mul_le_mul_of_nonneg_left (show 9 ≤ (x+2)^2 by nlinarith) (sq_nonneg (x-2))]
  obtain ⟨p1,p2⟩ := aux a x hx u (by linarith)
  obtain ⟨q1,q2⟩ := aux b y hy v (by linarith)
  obtain ⟨r1,r2⟩ := aux c z hz w (by linarith)
  have le : a+b+c-3 < (x-2)^2+(y-2)^2+(z-2)^2 := by linarith
  have z1 : a+b+c-3<3 := by linarith
  have z2 : 0<a+b+c+1 := by linarith
  have z3 := mul_lt_mul_of_pos_right le z2
  have z4 := mul_le_mul_of_nonneg_left (show a+b+c+1 ≤ 9 by linarith)
    (show 0 ≤ (x-2)^2+(y-2)^2+(z-2)^2 by positivity)
  nlinarith only [h,z3,z4,p2,q2,r2]

theorem ex435note3 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    6*Real.sqrt 29 ≤ 1/a+1/b+1/c+29*(a+b+c) := by
  have q (x : ℝ) (hx : 0<x) : 2*Real.sqrt 29 ≤ 1/x+29*x := by
    apply le_of_mul_le_mul_right _ hx
    rw [add_mul,one_div,inv_mul_cancel₀ hx.ne']
    have e := sq_nonneg (Real.sqrt 29*x-1)
    rw [sub_sq,mul_pow,Real.sq_sqrt (by norm_num)] at e
    linarith
  linarith [q a ha,q b hb,q c hc]

theorem ex433counter :
    1 < 1/Real.sqrt (1+3*100)+1/Real.sqrt (1+3*(1/100)) := by
  have h : 1/18 < 1/Real.sqrt (1+3*100) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤1+3*100 by norm_num),Real.sqrt_nonneg (1+3*100)]
  have e : 17/18 < 1/Real.sqrt (1+3*(1/100)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤1+3*(1/100) by norm_num),Real.sqrt_nonneg (1+3*(1/100))]
  linarith

end V34

#print axioms V34.ex322
#print axioms V34.ex435note3
#print axioms V34.ex433counter
