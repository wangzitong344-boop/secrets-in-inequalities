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
theorem ex321 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : a^2+b^2+c^2+d^2=1) :
    a*b*c*d ≤ (1-a)*(1-b)*(1-c)*(1-d) := by
  let s := a+b+c+d
  let p := a*b+a*c+a*d+b*c+b*d+c*d
  let r := a*b*c+b*c*d+c*d*a+d*a*b
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have u : 2*p=s^2-1 := by dsimp [p,s]; linarith
  have v : 1 ≤ s := by
    have q : 0 ≤ p := by dsimp [p]; positivity
    have z : 0 ≤ s := by dsimp [s]; positivity
    nlinarith
  have w : s ≤ 2 := by
    dsimp [s]
    nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
  have q : 9*s*r ≤ 4*p^2 := by
    dsimp [p,s,r]
    linarith only [sq_nonneg (a*b-c*d),sq_nonneg (a*c-b*d),sq_nonneg (a*d-b*c),
      sq_nonneg (a*b-a*c),sq_nonneg (a*b-a*d),sq_nonneg (a*c-a*d),
      sq_nonneg (b*a-b*c),sq_nonneg (b*a-b*d),sq_nonneg (b*c-b*d),
      sq_nonneg (c*a-c*b),sq_nonneg (c*a-c*d),sq_nonneg (c*b-c*d),
      sq_nonneg (d*a-d*b),sq_nonneg (d*a-d*c),sq_nonneg (d*b-d*c)]
  have j : 2*(s+1)^2 ≤ 9*s := by nlinarith
  have G : 2*r ≤ (s-1)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (s+1)^2 by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right j hr, q,congrArg (fun z : ℝ => z^2) u]
  dsimp [r,s] at G
  linarith

theorem ex331 (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) (h : x+y+z=1) :
    (Real.sqrt 3-1)^3 ≤ (1/Real.sqrt x-1)*(1/Real.sqrt y-1)*(1/Real.sqrt z-1) := by
  let a := Real.sqrt x
  let b := Real.sqrt y
  let c := Real.sqrt z
  have ha : 0<a := Real.sqrt_pos_of_pos hx
  have hb : 0<b := Real.sqrt_pos_of_pos hy
  have hc : 0<c := Real.sqrt_pos_of_pos hz
  have H : a^2+b^2+c^2=1 := by
    dsimp [a,b,c]
    rw [Real.sq_sqrt hx.le,Real.sq_sqrt hy.le,Real.sq_sqrt hz.le,h]
  let t := Real.sqrt 3
  have ht : 0<t := Real.sqrt_pos_of_pos (by norm_num)
  have t2 : t^2=3 := Real.sq_sqrt (by norm_num)
  let s := a+b+c
  let p := a*b+b*c+c*a
  have u : 2*p=s^2-1 := by dsimp [p,s]; linarith
  have v : 1 ≤ s := by
    have q : 0 ≤ p := by dsimp [p]; positivity
    have z : 0 ≤ s := by dsimp [s]; positivity
    nlinarith
  have w : s ≤ t := by
    dsimp [s]
    nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  have q : 3*s*(a*b*c) ≤ p^2 := by
    dsimp [p,s]
    linarith only [sq_nonneg (a*b-b*c),sq_nonneg (b*c-c*a),sq_nonneg (c*a-a*b)]
  have j : (2+2*(t-1)^3)*(s+1)^2 ≤ 12*s := by
    have m : 2+2*(t-1)^3 = 12*t-18 := by nlinarith [congrArg (fun r : ℝ => t*r) t2]
    rw [m]
    have e : 0 ≤ (t-s)*(s*t-1) := mul_nonneg (by linarith) (by nlinarith)
    have f : (12*t-18)*(t+1)^2=12*t := by
      nlinarith [congrArg (fun r : ℝ => t*r) t2]
    apply le_of_mul_le_mul_left _ ht
    nlinarith only [mul_nonneg (show 0≤12*t-18 by nlinarith) e, congrArg (fun r : ℝ => r*s) f]
  have G : (2+2*(t-1)^3)*(a*b*c) ≤ (s-1)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < (s+1)^2 by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right j (show 0≤a*b*c by positivity), q,congrArg (fun z : ℝ => z^2) u]
  change (t-1)^3 ≤ (1/a-1)*(1/b-1)*(1/c-1)
  field_simp
  rw [le_div_iff₀ (by positivity)]
  dsimp [s] at G
  linarith

theorem ex334 (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    1 ≤ x/Real.sqrt (x^2+8*y*z)+y/Real.sqrt (y^2+8*z*x)+z/Real.sqrt (z^2+8*x*y) := by
  let s := x+y+z
  have hs : 0<s := by dsimp [s]; positivity
  have aux (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
      3*a*s^2-a*(a^2+8*b*c) ≤ 2*s^3*(a/Real.sqrt (a^2+8*b*c)) := by
    let t := Real.sqrt (a^2+8*b*c)
    have ht : 0<t := by dsimp [t]; positivity
    have e : t^2=a^2+8*b*c := Real.sq_sqrt (by positivity)
    change _ ≤ 2*s^3*(a/t)
    rw [← mul_div_assoc,le_div_iff₀ ht,← e]
    linarith only [mul_nonneg (mul_nonneg ha.le (sq_nonneg (s-t))) (show 0 ≤ 2*s+t by positivity)]
  have E : x*(x^2+8*y*z)+y*(y^2+8*z*x)+z*(z^2+8*x*y) ≤ s^3 := by
    dsimp [s]
    linarith only [mul_nonneg hx.le (sq_nonneg (y-z)),mul_nonneg hy.le (sq_nonneg (z-x)),mul_nonneg hz.le (sq_nonneg (x-y))]
  apply le_of_mul_le_mul_left _ (show 0 < 2*s^3 by positivity)
  dsimp [s] at E aux ⊢
  linarith only [E,aux x y z hx hy hz,aux y z x hy hz hx,aux z x y hz hx hy]

end V34

#print axioms V34.ex321
#print axioms V34.ex331
#print axioms V34.ex334
