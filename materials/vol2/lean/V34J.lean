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
private theorem posGap (P : ℝ → ℝ → ℝ → ℝ)
    (sym : ∀ a b c, P a b c = P b a c)
    (cyc : ∀ a b c, P a b c = P b c a)
    (base : ∀ u v w : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w →
      0 ≤ P w (v+w) (u+v+w))
    (a b c : ℝ) (t1 : 0≤a) (t2 : 0≤b) (t3 : 0≤c) : 0 ≤ P a b c := by
  have main (x y z : ℝ) (h : x ≤ z) (g : y ≤ z) (t : 0 ≤ x) (r : 0 ≤ y) : 0 ≤ P x y z := by
    rcases le_total x y with e|e
    · convert base (z-y) (y-x) x (by linarith) (by linarith) (by linarith) using 2 <;> ring
    · rw [sym]
      convert base (z-x) (x-y) y (by linarith) (by linarith) (by linarith) using 2 <;> ring
  rcases le_total a c with p | p
  · rcases le_total b c with q | q
    · exact main a b c p q t1 t2
    · rw [← cyc c a b]
      exact main c a b q (p.trans q) t3 t1
  · rcases le_total b a with q | q
    · rw [cyc]
      exact main b c a q p t2 t3
    · rw [← cyc c a b]
      exact main c a b (p.trans q) q t3 t1

theorem ex333 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : a^2+b^2+c^2=3) : 8 ≤ (3-a*b)*(3-b*c)*(3-c*a) := by
  let P := fun x y z : ℝ =>
    let s := x^2+y^2+z^2
    27*(s-x*y)*(s-y*z)*(s-z*x)-8*s^3
  have e : 0 ≤ P a b c := by
    apply posGap P _ _ _ _ _ _ ha.le hb.le hc.le
    · intro x y z; dsimp [P]; ring
    · intro x y z; dsimp [P]; ring
    · intro u v w hu hv hw; dsimp [P]; ring_nf; positivity
  dsimp [P] at e
  rw [h] at e
  linarith only [e]

theorem ex332bound (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (t1 : x<y+z) (t2 : y<z+x) (t3 : z<x+y)
    (h : 1/x+1/y+1/z=3) :
    2*Real.sqrt (5/3) ≤ Real.sqrt (x+y-z)+Real.sqrt (y+z-x)+Real.sqrt (z+x-y) := by
  let a := Real.sqrt (y+z-x)
  let b := Real.sqrt (z+x-y)
  let c := Real.sqrt (x+y-z)
  have ha : 0<a := Real.sqrt_pos_of_pos (sub_pos.mpr t1)
  have hb : 0<b := Real.sqrt_pos_of_pos (sub_pos.mpr t2)
  have hc : 0<c := Real.sqrt_pos_of_pos (sub_pos.mpr t3)
  have e : a^2=y+z-x := Real.sq_sqrt (by linarith)
  have f : b^2=z+x-y := Real.sq_sqrt (by linarith)
  have g : c^2=x+y-z := Real.sq_sqrt (by linarith)
  let P := fun x y z : ℝ =>
    let d := x^2+y^2
    let l := y^2+z^2
    let r := z^2+x^2
    (d*l+l*r+r*d)*(x+y+z)^2-10*d*l*r
  have q : 0 ≤ P a b c := by
    apply posGap P _ _ _ _ _ _ ha.le hb.le hc.le
    · intro x y z; dsimp [P]; ring
    · intro x y z; dsimp [P]; ring
    · intro u v w hu hv hw; dsimp [P]; ring_nf; positivity
  dsimp [P] at q
  rw [show a^2+b^2=2*z by linarith,show b^2+c^2=2*x by linarith,show c^2+a^2=2*y by linarith] at q
  have p : y*z+x*z+x*y=3*x*y*z := by field_simp at h; linarith
  have o : 20 ≤ 3*(a+b+c)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < x*y*z by positivity)
    linarith only [q,congrArg (fun u : ℝ => u*(a+b+c)^2) p]
  change _ ≤ c+a+b
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  linarith only [o]

end V34

#print axioms V34.ex333
#print axioms V34.ex332bound
