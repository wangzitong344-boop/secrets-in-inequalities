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
private def D (a b c d : ℝ) := a^4+b^4+c^4+d^4+2*a*b*c*d-
    (a^2*b^2+a^2*c^2+a^2*d^2+b^2*c^2+b^2*d^2+c^2*d^2)
private theorem step (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    0 ≤ D (a+d) (b+d) (c+d) d := by
  have x : 0 ≤ (a^2-b^2)^2+(b^2-c^2)^2+(c^2-a^2)^2 := by positivity
  have y : 0 ≤ d*((a+b)*(a-b)^2+(b+c)*(b-c)^2+(c+a)*(c-a)^2+a*b*c) := by positivity
  have z : 0 ≤ d^2*((a-b)^2+(b-c)^2+(c-a)^2+a^2+b^2+c^2) := by positivity
  unfold D
  linarith only [x,y,z]
theorem ex1314 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    a^2*b^2+a^2*c^2+a^2*d^2+b^2*c^2+b^2*d^2+c^2*d^2 ≤ a^4+b^4+c^4+d^4+2*a*b*c*d := by
  have u (x y z t : ℝ) (ht : 0≤t) (h : t≤x ∧ t≤y ∧ t≤z) : 0 ≤ D x y z t := by
    simpa using step (x-t) (y-t) (z-t) t (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2.1)
      (sub_nonneg.mpr h.2.2) ht
  have m : a≤b ∧ a≤c ∧ a≤d ∨ b≤c ∧ b≤d ∧ b≤a ∨ c≤d ∧ c≤a ∧ c≤b ∨ d≤a ∧ d≤b ∧ d≤c := by
    rcases le_total a b with i|i <;> rcases le_total c d with j|j
    · rcases le_total a c with h|h
      · exact .inl ⟨i,h,h.trans j⟩
      · exact .inr (.inr (.inl ⟨j,h,h.trans i⟩))
    · rcases le_total a d with h|h
      · exact .inl ⟨i,h.trans j,h⟩
      · exact .inr (.inr (.inr ⟨h,h.trans i,j⟩))
    · rcases le_total b c with h|h
      · exact .inr (.inl ⟨h,h.trans j,i⟩)
      · exact .inr (.inr (.inl ⟨j,h.trans i,h⟩))
    · rcases le_total b d with h|h
      · exact .inr (.inl ⟨h.trans j,h,i⟩)
      · exact .inr (.inr (.inr ⟨h.trans i,h,j⟩))
  unfold D at u
  rcases m with h|h|h|h
  · linarith only [u b c d a ha h]
  · linarith only [u c d a b hb h]
  · linarith only [u d a b c hc h]
  · linarith only [u a b c d hd h]
private theorem weighted (x y z r s t : ℝ) (hr : 0<r) (hs : 0<s) (ht : 0<t) :
    (x+y+z)^2 ≤ (r+s+t)*(x^2/r+y^2/s+z^2/t) := by
  have h : 0 ≤ t*(s*x-r*y)^2+r*(t*y-s*z)^2+s*(r*z-t*x)^2 := by positivity
  field_simp
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [h]
theorem ex513 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hab : 0<a+2*b) (hbc : 0<b+2*c) (hca : 0<c+2*a) :
    a/√(a+2*b)+b/√(b+2*c)+c/√(c+2*a) ≤ √(3/2)*√(a+b+c) := by
  have g := weighted (a/√(a+2*b)) (b/√(b+2*c)) (c/√(c+2*a))
    (c+2*a) (a+2*b) (b+2*c) hca hab hbc
  simp only [div_pow,Real.sq_sqrt hab.le,Real.sq_sqrt hbc.le,Real.sq_sqrt hca.le] at g
  have h : a^2/(a+2*b)/(c+2*a)+b^2/(b+2*c)/(a+2*b)+c^2/(c+2*a)/(b+2*c) ≤ 1/2 := by
    field_simp
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [show 0≤a*b*c*(a+2*b)*(b+2*c)*(c+2*a) by positivity]
  have l := mul_le_mul_of_nonneg_left h (show 0≤c+2*a+(a+2*b)+(b+2*c) by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3/2), Real.sq_sqrt (by positivity)]
  linarith only [l,g]
end Rev

#print axioms Rev.ex1314
#print axioms Rev.ex513
