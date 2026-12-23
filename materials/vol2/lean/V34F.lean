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
private theorem acuteGap (P : ℝ → ℝ → ℝ → ℝ)
    (sym : ∀ a b c, P a b c = P b a c)
    (cyc : ∀ a b c, P a b c = P b c a)
    (base : ∀ u v w : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w →
      0 ≤ P (v+2*w) (u+v+2*w) (u+2*v+2*w))
    (a b c : ℝ) (t1 : a≤b+c) (t2 : b≤c+a) (t3 : c≤a+b) : 0 ≤ P a b c := by
  have main (x y z : ℝ) (h : x ≤ z) (g : y ≤ z) (t : z ≤ x+y) : 0 ≤ P x y z := by
    rcases le_total x y with e|e
    · convert base (y-x) (z-y) ((x+y-z)/2) (by linarith) (by linarith) (by linarith) using 2 <;> ring
    · rw [sym]
      convert base (x-y) (z-x) ((x+y-z)/2) (by linarith) (by linarith) (by linarith) using 2 <;> ring
  rcases le_total a c with p | p
  · rcases le_total b c with q | q
    · exact main a b c p q t3
    · rw [← cyc c a b]
      exact main c a b q (p.trans q) t2
  · rcases le_total b a with q | q
    · rw [cyc]
      exact main b c a q p t1
    · rw [← cyc c a b]
      exact main c a b (p.trans q) q t2

theorem prac34 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (t1 : a^2 < b^2+c^2) (t2 : b^2 < c^2+a^2) (t3 : c^2 < a^2+b^2) :
    25 ≤ (a+b+c)*(a+b-c)*(-a+b+c)*(a-b+c)*(1/a^2+1/b^2+1/c^2)^2 := by
  let P := fun x y z : ℝ => (2*(x*y+y*z+z*x)-x^2-y^2-z^2)*(x*y+y*z+z*x)^2-25*(x*y*z)^2
  have h : 0 ≤ P (a^2) (b^2) (c^2) := by
    apply acuteGap P _ _ _ _ _ _ t1.le t2.le t3.le
    · intro x y z; dsimp [P]; ring
    · intro x y z; dsimp [P]; ring
    · intro u v w hu hv hw; dsimp [P]; ring_nf; positivity
  dsimp [P] at h
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [h]

theorem prac35 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (t1 : a^2 < b^2+c^2) (t2 : b^2 < c^2+a^2) (t3 : c^2 < a^2+b^2)
    (area : (a+b+c)*(a+b-c)*(-a+b+c)*(a-b+c)=16) :
    9/16 ≤ 1/a^4+1/b^4+1/c^4 := by
  let P := fun x y z : ℝ => (2*(x*y+y*z+z*x)-x^2-y^2-z^2)*((x*y)^2+(y*z)^2+(z*x)^2)-9*(x*y*z)^2
  have h : 0 ≤ P (a^2) (b^2) (c^2) := by
    apply acuteGap P _ _ _ _ _ _ t1.le t2.le t3.le
    · intro x y z; dsimp [P]; ring
    · intro x y z; dsimp [P]; ring
    · intro u v w hu hv hw; dsimp [P]; ring_nf; positivity
  dsimp [P] at h
  have e : 2*(a^2*b^2+b^2*c^2+c^2*a^2)-(a^2)^2-(b^2)^2-(c^2)^2=16 := by
    linarith only [area]
  rw [e] at h
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

theorem prac35eq :
    ∃ a : ℝ, 0<a ∧ (a+a+a)*(a+a-a)*(-a+a+a)*(a-a+a)=16 ∧
    1/a^4+1/a^4+1/a^4=9/16 := by
  let a := Real.sqrt (4/Real.sqrt 3)
  have ha : 0<a := by dsimp [a]; positivity
  have h : a^4=16/3 := by
    rw [show a^4=(a^2)^2 by ring]
    dsimp [a]
    rw [Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt (by positivity)]
    norm_num
  exact ⟨a,ha,by linarith,by rw [h];norm_num⟩

end V34

#print axioms V34.prac34
#print axioms V34.prac35
#print axioms V34.prac35eq
