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
namespace V2AJ
private noncomputable def W := √((71-17*√17)/32)
private noncomputable def F (x y z : ℝ) := (x-y)*(x-z)*(y-z)*(x+y+z)/(x*y*z)
private theorem quad (s : ℝ) (hs : 1≤s) : (2-s^2)*(s-1)^2 ≤ (71-17*√17)/32 := by
  let a := √17
  have h : a^2=17 := sq_sqrt (by norm_num)
  have ha : 0≤a := by unfold a; positivity
  have p : 0≤a-3 := by nlinarith
  have q : 0≤7-a := by nlinarith
  have t : 0≤s^2+s*((a-3)/2)+(11-5*a)/8 := by
    nlinarith only [hs,p,q,mul_nonneg (sub_nonneg.mpr hs) p]
  have k := mul_nonneg (sq_nonneg (s-(1+a)/4)) t
  change _ ≤ (71-17*a)/32
  apply sub_nonneg.mp
  refine le_trans k ?_
  exact le_of_eq (by
    linear_combination ((4*a*s-5*a-24*s^2+36*s+1)/128)*h)
private theorem upper (y z : ℝ) (hy : 0<y) (hz : 0<z) :
    (y-z)*(y+z-√(y^2+z^2))/(y^2+z^2) ≤ W := by
  let r := √(y^2+z^2)
  have hr : 0<r := by unfold r; positivity
  have e : r^2=y^2+z^2 := sq_sqrt (by positivity)
  have s : 1≤(y+z)/r := by rw [le_div_iff₀ hr]; nlinarith [mul_pos hy hz]
  have k := quad _ s
  apply le_of_sq_le_sq _ (by unfold W; positivity)
  have j := sq_sqrt (show (0:ℝ)≤17 by norm_num)
  have u : 0≤ (71-17*√17)/32 := by nlinarith
  unfold W
  rw [sq_sqrt u,← e]
  refine le_trans (le_of_eq ?_) k
  field_simp
  nlinarith only [congrArg (fun t : ℝ => t*(y+z-r)^2) e]
private theorem ordered (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (h1 : x≤1) (h2 : 1≤y^2+z^2) (u : y≤x) (v : z≤y) : |F x y z|≤W := by
  have d := sub_nonneg.mpr v
  have i := sub_nonneg.mpr u
  have j := sub_nonneg.mpr (v.trans u)
  have m : 0≤y^2+z^2-x^2 := by nlinarith
  have n : 0≤x*(y^2+z^2)-(y+z)*y*z := by
    linarith only [mul_nonneg (add_nonneg i j) (mul_pos hy hz).le,
      mul_nonneg hx.le (sq_nonneg (y-z)),mul_pos hx (mul_pos hy hz)]
  have l : 0≤y^2+z^2-√(y^2+z^2) := by
    nlinarith only [h2,sq_sqrt (show 0≤y^2+z^2 by positivity)]
  unfold F
  rw [abs_of_nonneg (by positivity)]
  apply le_trans _ (upper y z hy hz)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have b := mul_nonneg d (mul_nonneg m n)
  have c := mul_nonneg d (mul_nonneg (mul_pos hx (mul_pos hy hz)).le
    (add_nonneg (mul_nonneg (add_pos hy hz).le (sub_nonneg.mpr h1)) l))
  linear_combination b+c
private theorem rot (x y z : ℝ) : F x y z = F y z x := by unfold F; ring
private theorem sw (x y z : ℝ) : |F x y z|=|F y x z| := by
  rw [show F x y z= -F y x z by unfold F; ring,abs_neg]
private theorem symm (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (h1 : x≤1) (h2 : y≤1) (h3 : z≤1) (h : x^2+y^2+z^2=2) : |F x y z|≤W := by
  have low (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z)
      (h1 : x≤1) (h2 : y≤1) (h : x^2+y^2+z^2=2) (i : z≤x) (j : z≤y) : |F x y z|≤W := by
    rcases le_total y x with u|u
    · exact ordered x y z hx hy hz h1 (by nlinarith) u j
    rw [sw]
    exact ordered y x z hy hx hz h2 (by nlinarith) u i
  rcases le_total z x with i|i
  · rcases le_total z y with j|j
    · exact low _ _ _ hx hy hz h1 h2 h i j
    rw [←rot z x y]
    exact low _ _ _ hz hx hy h3 h1 (by linarith) j (j.trans i)
  rcases le_total x y with j|j
  · rw [rot]
    exact low _ _ _ hy hz hx h2 h3 (by linarith) j i
  rw [←rot z x y]
  exact low _ _ _ hz hx hy h3 h1 (by linarith) (j.trans i) j
theorem q13 (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (h : x+y+z=1)
    (hxy : 0<x+y) (hyz : 0<y+z) (hzx : 0<z+x) :
    (x-y)/√(x+y)+(y-z)/√(y+z)+(z-x)/√(z+x) ≤ √((71-17*√17)/32) := by
  let a := √(x+y)
  let b := √(y+z)
  let c := √(z+x)
  have ha : 0<a := by unfold a; positivity
  have hb : 0<b := by unfold b; positivity
  have hc : 0<c := by unfold c; positivity
  have ea : a^2=x+y := sq_sqrt hxy.le
  have eb : b^2=y+z := sq_sqrt hyz.le
  have ec : c^2=z+x := sq_sqrt hzx.le
  have m := symm a b c ha hb hc (by nlinarith) (by nlinarith) (by nlinarith) (by linarith)
  change (x-y)/a+(y-z)/b+(z-x)/c ≤ W
  apply le_trans _ ((neg_le_abs (F a b c)).trans m)
  rw [show x-y=c^2-b^2 by linarith,show y-z=a^2-c^2 by linarith,show z-x=b^2-a^2 by linarith]
  exact le_of_eq (by unfold F; field_simp; ring)
end V2AJ

#print axioms V2AJ.q13
