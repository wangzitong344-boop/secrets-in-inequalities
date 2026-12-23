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
theorem ex5110 (a b c d : ℝ) (h : a^2+b^2+c^2+d^2=4) :
    a^3+b^3+c^3+d^3+a*b*c+b*c*d+c*d*a+d*a*b ≤ 8 := by
  have aux (x y z w : ℝ) :
      0 ≤ (x-y)^2*(z^4+w^4+x^2*y^2-2/3*x*y*z*w)+5/3*x^2*y^2*(z-w)^2 := by
    have e : 0 ≤ z^4+w^4+x^2*y^2-2/3*x*y*z*w := by
      linarith only [sq_nonneg (z^2-w^2),sq_nonneg (x*y-z*w),
        sq_nonneg (x*y),sq_nonneg (z*w)]
    positivity
  apply le_of_sq_le_sq _ (by norm_num)
  have e : (a^2+b^2+c^2+d^2)^3=64 := by rw [h]; norm_num
  linarith only [e,aux a b c d,aux a c b d,aux a d b c,aux b c a d,aux b d a c,aux c d a b]

theorem q19_original_false :
    let a := (8:ℝ)/5
    let b := (6:ℝ)/5
    a^2+b^2=4 ∧ a^3+b^3<8 := by norm_num

theorem ex525 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    1 ≤ √(a^3/(a^3+(b+c)^3))+√(b^3/(b^3+(c+a)^3))+√(c^3/(c^3+(a+b)^3)) := by
  have aux (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
      x^2/(x^2+y^2+z^2) ≤ √(x^3/(x^3+(y+z)^3)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    have p : 0 ≤ (y-z)^2*(4*x^2+3*y^2+2*y*z+3*z^2)+ (y+z)^2*(2*x-y-z)^2 := by positivity
    linarith only [mul_nonneg (show 0 ≤ x^3 by positivity) p]
  have h := aux b c a hb hc ha
  have g := aux c a b hc ha hb
  rw [show b^2+c^2+a^2=a^2+b^2+c^2 by ring] at h
  rw [show c^2+a^2+b^2=a^2+b^2+c^2 by ring] at g
  have r := add_le_add (add_le_add (aux a b c ha hb hc) h) g
  rwa [← add_div, ← add_div, div_self (by positivity)] at r

theorem ex526 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : a^2+b^2+c^2+d^2=1) : a*b*c*d ≤ (1-a)*(1-b)*(1-c)*(1-d) := by
  have p : c*d ≤ (1-a)*(1-b) := by linarith only [h,sq_nonneg (a+b-1),sq_nonneg (c-d)]
  have q : a*b ≤ (1-c)*(1-d) := by linarith only [h,sq_nonneg (c+d-1),sq_nonneg (a-b)]
  linarith only [mul_le_mul p q (by positivity) (le_trans (by positivity) p)]

theorem ex538 (a b c x y z : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (ta : a<b+c) (tb : b<c+a) (tc : c<a+b) :
    (x*y+y*z+z*x)*(a^2*b^2+b^2*c^2+c^2*a^2) ≤
    (y*a^2+z*b^2+x*c^2)*(z*a^2+x*b^2+y*c^2) := by
  have e : 0 ≤ (b+c-a)*(a+b-c)*(c+a-b)*(a+b+c)*(c^2*y-b^2*z)^2 := by
    have ea := sub_pos.mpr ta
    have eb := sub_pos.mpr tb
    have ec := sub_pos.mpr tc
    positivity
  apply le_of_mul_le_mul_left _ (show 0 < 4*b^2*c^2 by positivity)
  linarith only [e,sq_nonneg (b^2*(a^2*y+b^2*z+c^2*x)+c^2*(a^2*z+b^2*x+c^2*y)-
    (y+z)*(a^2*b^2+a^2*c^2+b^2*c^2))]

theorem ex524 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a^2+b^2+c^2=1) :
    1 ≤ a/(1+b*c)+b/(1+c*a)+c/(1+a*b) ∧ a/(1+b*c)+b/(1+c*a)+c/(1+a*b) ≤ √2 := by
  have aux (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (e : x^2+y^2+z^2=1) :
      x^2 ≤ x/(1+y*z) ∧ (x+y+z)*(x/(1+y*z)) ≤ √2*x := by
    constructor
    · rw [le_div_iff₀ (by positivity)]
      have r : x*(1+y*z) ≤ 1 := by
        linarith only [congrArg (fun t : ℝ => x*t) e,mul_nonneg hx (sq_nonneg (y-z)),
          mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+2 by positivity)]
      linarith only [mul_le_mul_of_nonneg_left r hx]
    · have p : x+y+z ≤ √2*(1+y*z) := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
        linarith only [e,sq_nonneg (y+z-x),sq_nonneg (y*z)]
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right p hx]
  have x := aux a b c ha hb hc h
  have y := aux b c a hb hc ha (by linarith)
  have z := aux c a b hc ha hb (by linarith)
  constructor
  · linarith [x.1,y.1,z.1]
  · have s : 0 < a+b+c := by
      by_contra! r
      have : a=0 := by linarith
      have : b=0 := by linarith
      have : c=0 := by linarith
      nlinarith
    apply le_of_mul_le_mul_left _ s
    linarith only [x.2,y.2,z.2]
end Rev

#print axioms Rev.ex5110
#print axioms Rev.q19_original_false
#print axioms Rev.ex525
#print axioms Rev.ex526
#print axioms Rev.ex538
#print axioms Rev.ex524
