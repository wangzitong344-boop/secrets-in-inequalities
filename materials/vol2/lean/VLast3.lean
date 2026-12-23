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
namespace VLast3

private theorem tangent (x d t : ℝ) (hd : 0<d) : 2*t*x-d*t^2 ≤ x^2/d := by
  rw [le_div_iff₀ hd]
  linarith only [sq_nonneg (x-d*t)]

private theorem cs4 (x y z t d e f g : ℝ) (hd : 0<d) (he : 0<e) (hf : 0<f) (hg : 0<g) :
    (x+y+z+t)^2/(d+e+f+g) ≤ x^2/d+y^2/e+z^2/f+t^2/g := by
  let u := (x+y+z+t)/(d+e+f+g)
  convert add_le_add (add_le_add (add_le_add (tangent x d u hd) (tangent y e u he))
    (tangent z f u hf)) (tangent t g u hg) using 1
  dsimp [u]
  field_simp
  ring

theorem ex5411 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    1/(a*(1+b))+1/(b*(1+c))+1/(c*(1+d))+1/(d*(1+a)) ≥ 16/(1+8*√(a*b*c*d)) := by
  let k := √(√(a*b*c*d))
  have hk : 0 < k := by dsimp [k]; positivity
  have he : k^2 = √(a*b*c*d) := Real.sq_sqrt (by positivity)
  have hm : k^4=a*b*c*d := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, he, Real.sq_sqrt (by positivity)]
  have hr : ∃ x y z t : ℝ, 0<x ∧ 0<y ∧ 0<z ∧ 0<t ∧
      a=k*y/x ∧ b=k*z/y ∧ c=k*t/z ∧ d=k*x/t := by
    refine ⟨k^3,k^2*a,k*a*b,a*b*c,by positivity,by positivity,by positivity,by positivity,
      ?_,?_,?_,?_⟩
    · field_simp <;> ring
    · field_simp <;> ring
    · field_simp <;> ring
    · field_simp
      linarith only [hm]
  obtain ⟨x,y,z,t,hx,hy,hz,ht,ha',hb',hc',hd'⟩ := hr
  rw [← he,ha',hb',hc',hd']
  let D := k*x*(y+k*z)
  let E := k*y*(z+k*t)
  let F := k*z*(t+k*x)
  let G := k*t*(x+k*y)
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  have hg : 16/(1+8*k^2) ≤ (x+y+z+t)^2/(D+E+F+G) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    dsimp [D,E,F,G]
    linarith only [sq_nonneg (x+z-y-t),show 0 ≤ (2*k-1)^2*(x+z)*(y+t) by positivity,
      sq_nonneg (k*(x-z)),sq_nonneg (k*(y-t))]
  have h1 (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
      1/(k*y/x*(1+k*z/y)) = x^2/(k*x*(y+k*z)) := by
    field_simp <;> ring
  rw [h1 x y z hx hy hz,h1 y z t hy hz ht,h1 z t x hz ht hx,h1 t x y ht hx hy]
  exact hg.trans (cs4 x y z t D E F G hD hE hF hG)

end VLast3

#print axioms VLast3.ex5411
