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

def gap64 (a b c : ℝ) := (5*((b+c)^2+(c+a)^2+(a+b)^2)-2*((b+c)*(c+a)+(c+a)*(a+b)+(a+b)*(b+c)))*((c+a)+(a+b))*((a+b)+(b+c))*((b+c)+(c+a))-2*((b+c)^2+(c+a)^2+(a+b)^2)*((b+c)*((a+b)+(b+c))*((b+c)+(c+a)) + (c+a)*((b+c)+(c+a))*((c+a)+(a+b)) + (a+b)*((c+a)+(a+b))*((a+b)+(b+c)))
private theorem case64_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap64 (x+y+z) (y+z) z := by
  unfold gap64
  ring_nf
  positivity
private theorem case64_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap64 (y+z) (x+y+z) z := by
  unfold gap64
  ring_nf
  positivity
theorem nonneg64 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap64 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap64 u v w := by
    rcases le_total v u with h | h
    · convert case64_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case64_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap64
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap64
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap64
      ring

theorem q64 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hta : a ≤ b+c) (htb : b ≤ c+a) (htc : c ≤ a+b) :
    a/(b+c)+b/(c+a)+c/(a+b)+(a*b+b*c+c*a)/(a^2+b^2+c^2) ≤ 5/2 := by
  have g := nonneg64 ((b+c-a)/2) ((c+a-b)/2) ((a+b-c)/2) (by linarith) (by linarith) (by linarith)
  unfold gap64 at g
  rw [show (c+a-b)/2+(a+b-c)/2=a by ring, show (a+b-c)/2+(b+c-a)/2=b by ring,
    show (b+c-a)/2+(c+a-b)/2=c by ring] at g
  field_simp
  first | rw [div_le_div_iff₀ (by positivity) (by positivity)] | rw [le_div_iff₀ (by positivity)]
  linarith only [g]

def gap66 (a b c : ℝ) := (3*a^3*(2*b^2-b*c+2*c^2)*(2*c^2-c*a+2*a^2) + 3*b^3*(2*c^2-c*a+2*a^2)*(2*a^2-a*b+2*b^2) + 3*c^3*(2*a^2-a*b+2*b^2)*(2*b^2-b*c+2*c^2)) - (a+b+c)*(2*a^2-a*b+2*b^2)*(2*b^2-b*c+2*c^2)*(2*c^2-c*a+2*a^2)
private theorem case66_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap66 (x+y+z) (y+z) z := by
  unfold gap66
  ring_nf
  positivity
private theorem case66_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap66 (y+z) (x+y+z) z := by
  unfold gap66
  ring_nf
  positivity
theorem nonneg66 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap66 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap66 u v w := by
    rcases le_total v u with h | h
    · convert case66_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case66_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap66
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap66
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap66
      ring

theorem q66 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a+b+c)/3 ≤ a^3/(2*a^2-a*b+2*b^2)+b^3/(2*b^2-b*c+2*c^2)+c^3/(2*c^2-c*a+2*a^2) := by
  have g := nonneg66 a b c ha.le hb.le hc.le
  unfold gap66 at g
  have h : 0 < 2*a^2-a*b+2*b^2 := by nlinarith [sq_nonneg (a-b)]
  have i : 0 < 2*b^2-b*c+2*c^2 := by nlinarith [sq_nonneg (b-c)]
  have j : 0 < 2*c^2-c*a+2*a^2 := by nlinarith [sq_nonneg (c-a)]
  field_simp
  first | rw [div_le_div_iff₀ (by positivity) (by positivity)] | rw [le_div_iff₀ (by positivity)]
  linarith only [g]

def gap68 (a b c : ℝ) := 13*(a+b+c)^6+27*a*b*c*(a+b+c)^3-27*(a*(a+b+c)+3*b^2)*(b*(b+c+a)+3*c^2)*(c*(c+a+b)+3*a^2)
private theorem case68_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap68 (x+y+z) (y+z) z := by
  unfold gap68
  rcases le_total y x with h | h
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
private theorem case68_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap68 (y+z) (x+y+z) z := by
  unfold gap68
  ring_nf
  positivity
theorem nonneg68 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap68 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap68 u v w := by
    rcases le_total v u with h | h
    · convert case68_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case68_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap68
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap68
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap68
      ring

theorem q68 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c = 3) :
    (a+b^2)*(b+c^2)*(c+a^2) ≤ 13+a*b*c := by
  have g := nonneg68 a b c ha hb hc
  unfold gap68 at g
  rw [show b+c+a=3 by linarith,show c+a+b=3 by linarith,hs] at g
  linarith only [g]

def gap69 (a b c : ℝ) := ((b+c)^2*(b^2+c*a)*(c^2+a*b) + (c+a)^2*(c^2+a*b)*(a^2+b*c) + (a+b)^2*(a^2+b*c)*(b^2+c*a)) - 6*(a^2+b*c)*(b^2+c*a)*(c^2+a*b)
private theorem case69_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap69 (x+y+z) (y+z) z := by
  unfold gap69
  ring_nf
  positivity
private theorem case69_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap69 (y+z) (x+y+z) z := by
  unfold gap69
  ring_nf
  positivity
theorem nonneg69 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap69 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap69 u v w := by
    rcases le_total v u with h | h
    · convert case69_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case69_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap69
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap69
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap69
      ring

theorem q69 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    6 ≤ (a+b)^2/(c^2+a*b)+(b+c)^2/(a^2+b*c)+(c+a)^2/(b^2+c*a) := by
  have g := nonneg69 a b c ha.le hb.le hc.le
  unfold gap69 at g
  field_simp
  first | rw [div_le_div_iff₀ (by positivity) (by positivity)] | rw [le_div_iff₀ (by positivity)]
  linarith only [g]

end VolOneA

#print axioms VolOneA.nonneg64
#print axioms VolOneA.q64
#print axioms VolOneA.nonneg66
#print axioms VolOneA.q66
#print axioms VolOneA.nonneg68
#print axioms VolOneA.q68
#print axioms VolOneA.nonneg69
#print axioms VolOneA.q69
