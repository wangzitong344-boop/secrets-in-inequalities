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
namespace VLast2

private theorem tangent (x d t : ℝ) (hd : 0<d) : 2*t*x-d*t^2 ≤ x^2/d := by
  rw [le_div_iff₀ hd]
  linarith only [sq_nonneg (x-d*t)]

private theorem cs3 (x y z d e f : ℝ) (hd : 0<d) (he : 0<e) (hf : 0<f) :
    (x+y+z)^2/(d+e+f) ≤ x^2/d+y^2/e+z^2/f := by
  let t := (x+y+z)/(d+e+f)
  convert add_le_add (add_le_add (tangent x d t hd) (tangent y e t he)) (tangent z f t hf) using 1
  dsimp [t]
  field_simp
  ring

private theorem cyclicFourth (a b c : ℝ) :
    3*(a^3*b+b^3*c+c^3*a) ≤ (a^2+b^2+c^2)^2 := by
  let x := a-b
  let y := b-c
  let A := x^2+x*y+y^2
  have h : 0 ≤ A := by dsimp [A]; nlinarith [sq_nonneg (x+y)]
  rcases h.eq_or_lt with h|h
  · have hx : a=b := by dsimp [A,x,y] at h; nlinarith [sq_nonneg (a-c), sq_nonneg (b-c)]
    have hy : b=c := by dsimp [A,x,y] at h; rw [hx] at h; nlinarith
    rw [hx, hy]
    linarith
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right (show (0:ℝ)<4*A by positivity)]
  convert (show 0 ≤ (2*A*c+x^3-2*x^2*y-3*x*y^2+y^3)^2+
    3*(x^3+2*x^2*y-x*y^2-y^3)^2 by positivity) using 1
  dsimp [A,x,y]
  ring

private theorem ratios (a b c k : ℝ) (ha : 0<a) (hb : 0<b) (hk : 0<k) (hm : k^3=a*b*c) :
    ∃ x y z : ℝ, 0<x ∧ 0<y ∧ 0<z ∧ a=k*y/x ∧ b=k*z/y ∧ c=k*x/z := by
  refine ⟨k^2,a*k,a*b, by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · field_simp <;> ring
  · field_simp <;> ring
  · field_simp
    linarith only [hm]

theorem ex545 (a b c k : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hm : k^3=a*b*c) :
    a/(1+a*b^2)+b/(1+b*c^2)+c/(1+c*a^2) ≥ 3*k/(1+a*b*c) := by
  have hk : 0 < k := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) h
    linarith only [hm,hn,show 0 < a*b*c by positivity]
  rw [← hm]
  obtain ⟨x,y,z,hx,hy,hz,ha',hb',hc'⟩ := ratios a b c k ha hb hk hm
  rw [ha',hb',hc']
  let D := x*y^3+k^3*y^2*z^2
  let E := y*z^3+k^3*z^2*x^2
  let F := z*x^3+k^3*x^2*y^2
  have hd : 0 < D := by dsimp [D]; positivity
  have he' : 0 < E := by dsimp [E]; positivity
  have hf : 0 < F := by dsimp [F]; positivity
  have hg : 3/(1+k^3) ≤ (y^2+z^2+x^2)^2/(D+E+F) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    dsimp [D,E,F]
    have h : 3*(x^2*y^2+y^2*z^2+z^2*x^2) ≤ (x^2+y^2+z^2)^2 := by
      linarith only [sq_nonneg (x^2-y^2),sq_nonneg (y^2-z^2),sq_nonneg (z^2-x^2)]
    linarith only [cyclicFourth z y x,mul_le_mul_of_nonneg_left h (show 0 ≤ k^3 by positivity)]
  have hu'' := mul_le_mul_of_nonneg_left
    (hg.trans (cs3 (y^2) (z^2) (x^2) D E F hd he' hf)) (show 0 ≤ k by positivity)
  change 3*k/(1+k^3) ≤ _
  convert hu'' using 1
  · ring
  · dsimp [D,E,F]
    field_simp
    ring

theorem ex548 (a b c u : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hu : u^3=a^2*b^2*c^2) :
    a^3/(1+a*b)^2+b^3/(1+b*c)^2+c^3/(1+c*a)^2 ≥ 3*a*b*c/(1+u)^2 := by
  have hu' : 0 < u := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) h
    linarith only [hu,hn,show 0 < a^2*b^2*c^2 by positivity]
  let k := √u
  have hk : 0 < k := by dsimp [k]; positivity
  have he : k^2=u := Real.sq_sqrt hu'.le
  have hm : k^3=a*b*c := by
    have h1 : (k^3)^2=(a*b*c)^2 := by
      calc
        _ = (k^2)^3 := by ring
        _ = _ := by rw [he,hu]; ring
    nlinarith only [h1,show 0 < k^3 by positivity,show 0 < a*b*c by positivity]
  rw [← he,show 3*a*b*c=3*k^3 by rw [hm];ring]
  obtain ⟨x,y,z,hx,hy,hz,ha',hb',hc'⟩ := ratios a b c k ha hb hk hm
  rw [ha',hb',hc']
  let D := x*y*(x+k^2*z)^2
  let E := y*z*(y+k^2*x)^2
  let F := z*x*(z+k^2*y)^2
  have hd : 0 < D := by dsimp [D]; positivity
  have he' : 0 < E := by dsimp [E]; positivity
  have hf : 0 < F := by dsimp [F]; positivity
  have hg : 3/(1+k^2)^2 ≤ (y^2+z^2+x^2)^2/(D+E+F) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    dsimp [D,E,F]
    have h : 3*x*y*z*(x+y+z) ≤ (x^2+y^2+z^2)^2 := by
      linarith only [sq_nonneg (x^2-y^2),sq_nonneg (y^2-z^2),sq_nonneg (z^2-x^2),
        sq_nonneg (x*y-y*z),sq_nonneg (y*z-z*x),sq_nonneg (z*x-x*y)]
    linarith only [cyclicFourth x y z,mul_le_mul_of_nonneg_left h (show 0 ≤ k^4+2*k^2 by positivity)]
  have hu'' := mul_le_mul_of_nonneg_left
    (hg.trans (cs3 (y^2) (z^2) (x^2) D E F hd he' hf)) (show 0 ≤ k^3 by positivity)
  change 3*k^3/(1+k^2)^2 ≤ _
  convert hu'' using 1
  · ring
  · dsimp [D,E,F]
    field_simp
    ring

end VLast2

#print axioms VLast2.ex545
#print axioms VLast2.ex548
