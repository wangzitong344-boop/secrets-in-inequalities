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

open Real
private theorem lower137 (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (h : x+y+z=1) (i : z≤y) (j : y≤x) :
    √3 ≤ √(x+(y-z)^2)+√(y+(z-x)^2)+√(z+(x-y)^2) := by
  have aux (u v a b : ℝ) (hu : 0≤u) (hv : 0≤v) :
      √u*√v+a*b ≤ √(u+a^2)*√(v+b^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    have t : (√u*√v+a*b)^2+(a*√v-b*√u)^2=(u+a^2)*(v+b^2) := by
      calc
        _ = ((√u)^2+a^2)*((√v)^2+b^2) := by ring
        _ = _ := by rw [sq_sqrt hu,sq_sqrt hv]
    linarith only [t,sq_nonneg (a*√v-b*√u)]
  have p (a b c : ℝ) (hc : 0≤c) (i : c≤b) (j : b≤a) :
      (a^2+b^2+c^2)*((a-b)^2+(b-c)^2+(c-a)^2) ≤ 4*(a^2-c^2)^2 := by
    obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le i
    obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le j
    rw [← sub_nonneg]
    ring_nf
    positivity
  have g := p _ _ _ (sqrt_nonneg z) (Real.sqrt_le_sqrt i) (Real.sqrt_le_sqrt j)
  rw [sq_sqrt hx,sq_sqrt hy,sq_sqrt hz,h,one_mul] at g
  rw [show (z-x)^2=(x-z)^2 by ring]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by norm_num)]
  linarith only [g,h,sq_sqrt hx,sq_sqrt hy,sq_sqrt hz,
    aux x y (y-z) (x-z) hx hy,aux y z (x-z) (x-y) hy hz,aux z x (x-y) (y-z) hz hx,
    Real.sq_sqrt (show 0≤x+(y-z)^2 by positivity),Real.sq_sqrt (show 0≤y+(x-z)^2 by positivity),
    Real.sq_sqrt (show 0≤z+(x-y)^2 by positivity)]

theorem p137_note (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (h : x+y+z=1) :
    √3 ≤ √(x+(y-z)^2)+√(y+(z-x)^2)+√(z+(x-y)^2) := by
  have aux (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
      (s : a+b+c=1) (i : c≤a) (j : c≤b) :
      √3 ≤ √(a+(b-c)^2)+√(b+(c-a)^2)+√(c+(a-b)^2) := by
    rcases le_total b a with e|e
    · exact lower137 a b c ha hb hc s j e
    rw [show (b-c)^2=(c-b)^2 by ring,show (c-a)^2=(a-c)^2 by ring,show (a-b)^2=(b-a)^2 by ring]
    linarith only [lower137 b a c hb ha hc (by linarith) i e]
  rcases le_total z x with i|i
  · rcases le_total z y with j|j
    · exact aux x y z hx hy hz h i j
    · linarith only [aux z x y hz hx hy (by linarith) j (j.trans i)]
  · rcases le_total x y with j|j
    · linarith only [aux y z x hy hz hx (by linarith) j i]
    · linarith only [aux z x y hz hx hy (by linarith) (j.trans i) j]

#print axioms VolOneA.p137_note
