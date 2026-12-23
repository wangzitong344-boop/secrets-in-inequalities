import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
open Finset
namespace VolOneA

def gap65 (a b c : ℝ) := (a+b+c)^6-64*(a^2+b*c)*(b^2+c*a)*(c^2+a*b)
private theorem case65_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap65 (x+y+z) (y+z) z := by
  unfold gap65
  ring_nf
  positivity
private theorem case65_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap65 (y+z) (x+y+z) z := by
  unfold gap65
  ring_nf
  positivity
theorem nonneg65 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap65 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap65 u v w := by
    rcases le_total v u with h | h
    · convert case65_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case65_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap65
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap65
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap65
      ring

theorem q65 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : 0 < a^2+b*c) (hb' : 0 < b^2+c*a) (hc' : 0 < c^2+a*b) :
    6/(a+b+c) ≤ 1/Real.sqrt (a^2+b*c)+1/Real.sqrt (b^2+c*a)+1/Real.sqrt (c^2+a*b) := by
  have g := nonneg65 a b c ha hb hc
  unfold gap65 at g
  have hs : 0 < a+b+c := by
    by_contra! H
    rw [show a=0 by linarith,show b=0 by linarith] at ha'
    linarith
  let A := Real.sqrt (a^2+b*c)
  let B := Real.sqrt (b^2+c*a)
  let C := Real.sqrt (c^2+a*b)
  have hA : 0 < A := Real.sqrt_pos.mpr ha'
  have hB : 0 < B := Real.sqrt_pos.mpr hb'
  have hC : 0 < C := Real.sqrt_pos.mpr hc'
  have hu : 8*A*B*C ≤ (a+b+c)^3 := by
    apply le_of_sq_le_sq _ (by positivity)
    simp only [mul_pow, show A^2 = a^2+b*c from Real.sq_sqrt ha'.le,
      show B^2 = b^2+c*a from Real.sq_sqrt hb'.le,show C^2 = c^2+a*b from Real.sq_sqrt hc'.le]
    linarith only [g]
  have am (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
      27*x*y*z ≤ (x+y+z)^3 := by
    have hh : 3*(x*y+y*z+z*x) ≤ (x+y+z)^2 := by
      linarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ x+y+z by positivity),
      show 0 ≤ x*(y-z)^2+y*(z-x)^2+z*(x-y)^2 by positivity]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (3:ℕ) ≠ 0 by decide)).mp
  refine le_trans ?_ (am (1/A) (1/B) (1/C) (by positivity) (by positivity) (by positivity))
  rw [div_pow]
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hu]

def gap67 (a b c : ℝ) := (a+b+c)^6-27*(a^2+b^2+c^2)*(a*b+b*c+c*a)^2
private theorem case67_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap67 (x+y+z) (y+z) z := by
  unfold gap67
  ring_nf
  positivity
private theorem case67_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap67 (y+z) (x+y+z) z := by
  unfold gap67
  ring_nf
  positivity
theorem nonneg67 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap67 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap67 u v w := by
    rcases le_total v u with h | h
    · convert case67_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case67_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap67
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap67
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap67
      ring

theorem q67 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    3*Real.sqrt (Real.sqrt ((a^4+b^4+c^4)/3)) ≤ a^2/b+b^2/c+c^2/a := by
  let U := a^2/b+b^2/c+c^2/a
  let S := a^2+b^2+c^2
  let T := a^2*b^2+b^2*c^2+c^2*a^2
  have hu : 0 < U := by unfold U; positivity
  have hs : 0 < S := by unfold S; positivity
  have ht : 0 < T := by unfold T; positivity
  have one (x y : ℝ) (hy : 0 < y) :
      3*S^2*U*x^2 ≤ 2*S^3*(x^2/y)+U^3*x^2*y^2 := by
    rw [← mul_div_assoc, div_add', le_div_iff₀ hy] <;>
      linarith only [show 0 ≤ x^2*(S-y*U)^2*(2*S+y*U) by positivity,hy]
  have hh : S^3 ≤ U^2*T := by
    apply le_of_mul_le_mul_left _ hu
    calc
      _ = 3*S^2*U*a^2+3*S^2*U*b^2+3*S^2*U*c^2-2*S^3*(a^2/b+b^2/c+c^2/a) := by unfold U S; ring
      _ ≤ _ := by
        rw [show U*(U^2*T) = U^3*a^2*b^2+U^3*b^2*c^2+U^3*c^2*a^2 by unfold T; ring]
        linarith only [one a b hb,one b c hc,one c a ha]
  have g := nonneg67 (a^2) (b^2) (c^2) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
  unfold gap67 at g
  have hf : 27*(a^4+b^4+c^4) ≤ U^4 := by
    apply le_of_mul_le_mul_right _ (show 0 < T^2 by positivity)
    have h := pow_le_pow_left₀ (show 0 ≤ S^3 by positivity) hh 2
    unfold T S at *
    linarith only [g,h]
  apply le_of_sq_le_sq _ hu.le
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  convert hf using 1 <;> ring

end VolOneA

#print axioms VolOneA.nonneg65
#print axioms VolOneA.q65
#print axioms VolOneA.nonneg67
#print axioms VolOneA.q67
