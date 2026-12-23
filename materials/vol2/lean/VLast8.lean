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
namespace VLast8

private theorem core (x y z t : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) (ht : 0<t)
    (hm : x*y*z*t=1) :
    2^8*(x^4+1)*(y^4+1)*(z^4+1)*(t^4+1) ≤ (x^2+y^2+z^2+t^2)^6 := by
  let F := fun a b c d : ℝ => a^3+b*c*d
  let G := fun a b c d : ℝ => a^2-a*b+b^2+c*d
  let S := x^2+y^2+z^2+t^2
  have hs : 0 < S := by dsimp [S]; positivity
  have pair (a b c d : ℝ) :
      4*F a b c d*F b a c d ≤ (a+b)^2*G a b c d^2 := by
    calc
      _ ≤ (F a b c d+F b a c d)^2 := by linarith only [sq_nonneg (F a b c d-F b a c d)]
      _ = _ := by dsimp [F,G]; ring
  have gp (a b c d : ℝ) (hc : 0<c) (hd : 0<d) : 0 ≤ G a b c d := by
    dsimp [G]
    nlinarith only [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b,mul_pos hc hd]
  have hg : 4*G x y z t*G z t x y ≤ S^2 := by
    have he : S = G x y z t + G z t x y := by dsimp [S,G]; ring
    rw [he]
    linarith only [sq_nonneg (G x y z t-G z t x y)]
  have hxy : (x+y)*(z+t) ≤ S := by
    dsimp [S]
    linarith only [sq_nonneg (x-z),sq_nonneg (x-t),sq_nonneg (y-z),sq_nonneg (y-t)]
  have h1 : x^4+1=x*F x y z t := by dsimp [F]; linarith only [hm]
  have h2 : y^4+1=y*F y x z t := by dsimp [F]; linarith only [hm]
  have h3 : z^4+1=z*F z t x y := by dsimp [F]; linarith only [hm]
  have h4 : t^4+1=t*F t z x y := by dsimp [F]; linarith only [hm]
  rw [h1,h2,h3,h4]
  calc
    _ = 16*(4*F x y z t*F y x z t)*(4*F z t x y*F t z x y) := by
      linear_combination 256*F x y z t*F y x z t*F z t x y*F t z x y*hm
    _ ≤ 16*((x+y)^2*G x y z t^2)*((z+t)^2*G z t x y^2) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pair x y z t) (by norm_num)) (pair z t x y)
        (by dsimp [F]; positivity) (by positivity)
    _ = ((x+y)*(z+t))^2*(4*G x y z t*G z t x y)^2 := by ring
    _ ≤ S^2*(S^2)^2 := by
      have gp1 := gp x y z t hz ht
      have gp2 := gp z t x y hx hy
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hxy _) (pow_le_pow_left₀ (by positivity) hg _)
        (by positivity) (by positivity)
    _ = _ := by dsimp [S]; ring

theorem ex519 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hm : a*b*c*d=1) : 2^8*(a^2+1)*(b^2+1)*(c^2+1)*(d^2+1) ≤ (a+b+c+d)^6 := by
  have he : √a*√b*√c*√d=1 := by
    rw [← Real.sqrt_mul ha.le, ← Real.sqrt_mul (mul_pos ha hb).le,
      ← Real.sqrt_mul (by positivity),hm,Real.sqrt_one]
  have h := core (√a) (√b) (√c) (√d) (by positivity) (by positivity) (by positivity) (by positivity) he
  have hf (x : ℝ) (hx : 0<x) : (√x)^4 = x^2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hx.le]
  rwa [hf a ha,hf b hb,hf c hc,hf d hd,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,
    Real.sq_sqrt hc.le,Real.sq_sqrt hd.le] at h

end VLast8

#print axioms VLast8.ex519
