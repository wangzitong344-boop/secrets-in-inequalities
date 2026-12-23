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
theorem ex527 (a b c d k : ℝ) (hk : -(√3+1)/2 ≤ k) (hu : k ≤ (√3-1)/2) :
    (k+1)*(a^3*b+b^3*c+c^3*d+d^3*a) ≤ a^4+b^4+c^4+d^4+k*(a*b^3+b*c^3+c*d^3+d*a^3) := by
  have eq := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have pos : 0<2*k+3 := by nlinarith
  have lim : 0 ≤ (2*k+3)*(1-2*k)-1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hu)]
  have l (x y : ℝ) : 0≤(x-y)^2*((2*k+3)*x^2+2*x*y+(1-2*k)*y^2) := by
    apply mul_nonneg (sq_nonneg _)
    apply nonneg_of_mul_nonneg_left _ pos
    linarith only [sq_nonneg ((2*k+3)*x+y),mul_nonneg lim (sq_nonneg y)]
  linarith only [l a b, l b c, l c d, l d a]
private theorem f528 (a b x : ℝ) (ha : 0<a) (hb : 0<b) (hx : x^3=(a^3+b^3)/2) :
    x ≤ a+b-2+(1/a+1/b)/2 := by
  have e : x ≤ (a^2+b^2)/(a+b) := by
    by_contra! h
    have g := pow_lt_pow_left₀ h (by positivity) (show (3:ℕ)≠0 by decide)
    rw [hx,div_pow] at g
    have v := (div_lt_iff₀ (by positivity)).mp g
    linarith only [v, mul_nonneg (show 0≤(a-b)^4 by positivity) (show 0≤a^2+a*b+b^2 by positivity)]
  apply le_trans e
  field_simp
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [sq_nonneg (a+b-2*a*b)]
theorem ex528 (a b c d x y z t : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : 1/a+1/b+1/c+1/d=1)
    (hx : x^3=(a^3+b^3)/2) (hy : y^3=(b^3+c^3)/2) (hz : z^3=(c^3+d^3)/2) (ht : t^3=(d^3+a^3)/2) :
    x+y+z+t ≤ 2*(a+b+c+d)-4 := by
  linarith only [h,f528 a b x ha hb hx,f528 b c y hb hc hy,f528 c d z hc hd hz,f528 d a t hd ha ht]
private theorem f5315 (a b c d S : ℝ) (ha : 0<a) (hb : 0<b) (hS : 0<S)
    (h : S=a+b+c+d) (l : S=a*b*c+b*c*d+c*d*a+d*a*b) :
    √((a^2+1)/2) ≤ (a+b)/4+(a+c)*(a+d)/(2*S) := by
  have v : (a+c)*(a+d)/(2*S)=((a^2+1)/2)/(a+b) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    linarith only [l,show a^2*S=a^2*(a+b+c+d) by rw [h]]
  rw [v,←sub_le_iff_le_add']
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [sq_nonneg (√((a^2+1)/2)-(a+b)/2), Real.sq_sqrt (show 0 ≤ (a^2+1)/2 by positivity)]
theorem ex5315 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : a+b+c+d=a*b*c+b*c*d+c*d*a+d*a*b) :
    √((a^2+1)/2)+√((b^2+1)/2)+√((c^2+1)/2)+√((d^2+1)/2) ≤ a+b+c+d := by
  let S := a+b+c+d
  have p : 0<S := by dsimp [S];positivity
  have l : S=a+b+c+d := rfl
  have e : (a+c)*(a+d)/(2*S)+(b+d)*(b+a)/(2*S)+(c+a)*(c+b)/(2*S)+(d+b)*(d+c)/(2*S)=S/2 := by
    rw [← add_div,← add_div,← add_div]
    apply (div_eq_div_iff (by positivity) (by norm_num)).mpr
    dsimp [S];ring
  linarith only [l,e, f5315 a b c d S ha hb p l h,
    f5315 b c d a S hb hc p (by linarith) (by linarith),
    f5315 c d a b S hc hd p (by linarith) (by linarith),
    f5315 d a b c S hd ha p (by linarith) (by linarith)]
end Rev

#print axioms Rev.ex527
#print axioms Rev.ex528
#print axioms Rev.ex5315
