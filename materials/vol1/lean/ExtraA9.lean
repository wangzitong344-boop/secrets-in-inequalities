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


theorem p110_counterexamples : ∃ a b c : ℝ, 0≤a ∧ 0≤b ∧ 0≤c ∧
    0 < a*b+b*c+c*a ∧ 0 < b^2-b*c+c^2 ∧ 0 < c^2-c*a+a^2 ∧ 0 < a^2-a*b+b^2 ∧
    1/(b^2-b*c+c^2)+1/(c^2-c*a+a^2)+1/(a^2-a*b+b^2) < 6/(a*b+b*c+c*a) ∧
    a^2+b^2+c^2=2 ∧ 1 < 8*(a^2-a*b+b^2)*(b^2-b*c+c^2)*(c^2-c*a+a^2) := by
  exact ⟨1,1,0,by norm_num⟩

def gap1101 (a b c : ℝ) := (a^2*(c^2-c*a+a^2)*(a^2-a*b+b^2) + b^2*(a^2-a*b+b^2)*(b^2-b*c+c^2) + c^2*(b^2-b*c+c^2)*(c^2-c*a+a^2)) - 2*(b^2-b*c+c^2)*(c^2-c*a+a^2)*(a^2-a*b+b^2)
private theorem case1101_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap1101 (x+y+z) (y+z) z := by
  unfold gap1101
  ring_nf
  positivity
private theorem case1101_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap1101 (y+z) (x+y+z) z := by
  unfold gap1101
  ring_nf
  positivity
theorem nonneg1101 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap1101 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap1101 u v w := by
    rcases le_total v u with h | h
    · convert case1101_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case1101_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap1101
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap1101
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap1101
      ring

theorem p1101_note (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (p : 0 < b^2-b*c+c^2) (q : 0 < c^2-c*a+a^2) (r : 0 < a^2-a*b+b^2) :
    2 ≤ a^2/(b^2-b*c+c^2)+b^2/(c^2-c*a+a^2)+c^2/(a^2-a*b+b^2) := by
  have g := nonneg1101 a b c ha hb hc
  unfold gap1101 at g
  field_simp
  try rw [le_div_iff₀ (by positivity)]
  linarith only [g]

def gap1103 (a b c : ℝ) := ((a*b+b*c+c*a)*(c^2-c*a+a^2)*(a^2-a*b+b^2) + (b*c+c*a+a*b)*(a^2-a*b+b^2)*(b^2-b*c+c^2) + (c*a+a*b+b*c)*(b^2-b*c+c^2)*(c^2-c*a+a^2))-3*(b^2-b*c+c^2)*(c^2-c*a+a^2)*(a^2-a*b+b^2)
private theorem case1103_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap1103 (x+y+z) (y+z) z := by
  unfold gap1103
  ring_nf
  positivity
private theorem case1103_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap1103 (y+z) (x+y+z) z := by
  unfold gap1103
  ring_nf
  positivity
theorem nonneg1103 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap1103 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap1103 u v w := by
    rcases le_total v u with h | h
    · convert case1103_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case1103_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap1103
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap1103
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap1103
      ring

theorem p1103_note (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (p : 0 < b^2-b*c+c^2) (q : 0 < c^2-c*a+a^2) (r : 0 < a^2-a*b+b^2) (h : 0<a*b+b*c+c*a) :
    3/(a*b+b*c+c*a) ≤ 1/(b^2-b*c+c^2)+1/(c^2-c*a+a^2)+1/(a^2-a*b+b^2) := by
  have g := nonneg1103 a b c ha hb hc
  unfold gap1103 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]

def gap1104 (a b c : ℝ) := (a^2+b^2+c^2)^3-8*(b^2-b*c+c^2)*(c^2-c*a+a^2)*(a^2-a*b+b^2)
private theorem case1104_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap1104 (x+y+z) (y+z) z := by
  unfold gap1104
  ring_nf
  positivity
private theorem case1104_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap1104 (y+z) (x+y+z) z := by
  unfold gap1104
  ring_nf
  positivity
theorem nonneg1104 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap1104 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap1104 u v w := by
    rcases le_total v u with h | h
    · convert case1104_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case1104_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap1104
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap1104
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap1104
      ring

theorem p1104_note (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a^2+b^2+c^2=2) :
    (a^2-a*b+b^2)*(b^2-b*c+c^2)*(c^2-c*a+a^2) ≤ 1 := by
  have g := nonneg1104 a b c ha hb hc
  unfold gap1104 at g
  rw [h] at g
  linarith only [g]

def gap139 (a b c : ℝ) := (a*b+b*c+c*a)*((b+2*a)^2*(c^2)*(a^2) + (c+2*b)^2*(a^2)*(b^2) + (a+2*c)^2*(b^2)*(c^2))-9*(a+b+c)^2*a^2*b^2*c^2
private theorem case139_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap139 (x+y+z) (y+z) z := by
  unfold gap139
  ring_nf
  positivity
private theorem case139_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap139 (y+z) (x+y+z) z := by
  unfold gap139
  ring_nf
  positivity
theorem nonneg139 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap139 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap139 u v w := by
    rcases le_total v u with h | h
    · convert case139_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case139_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap139
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap139
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap139
      ring

theorem p139_note (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    9*(a+b+c)^2/(a*b+b*c+c*a) ≤ (1+2*a/b)^2+(1+2*b/c)^2+(1+2*c/a)^2 := by
  have g := nonneg139 a b c ha.le hb.le hc.le
  unfold gap139 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]

def gap145 (a b c : ℝ) := (2*a*(a+b+c)*((b+c+a)^2+9*b*c)*((c+a+b)^2+9*c*a) + 2*b*(b+c+a)*((c+a+b)^2+9*c*a)*((a+b+c)^2+9*a*b) + 2*c*(c+a+b)*((a+b+c)^2+9*a*b)*((b+c+a)^2+9*b*c)) - 1*((a+b+c)^2+9*a*b)*((b+c+a)^2+9*b*c)*((c+a+b)^2+9*c*a)
private theorem case145_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap145 (x+y+z) (y+z) z := by
  unfold gap145
  rcases le_total y x with h | h
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
private theorem case145_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap145 (y+z) (x+y+z) z := by
  unfold gap145
  ring_nf
  positivity
theorem nonneg145 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap145 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap145 u v w := by
    rcases le_total v u with h | h
    · convert case145_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case145_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap145
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap145
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap145
      ring

theorem p145_note (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a+b+c=3) :
    3/2 ≤ a/(1+a*b)+b/(1+b*c)+c/(1+c*a) := by
  have g := nonneg145 a b c ha.le hb.le hc.le
  unfold gap145 at g
  rw [show b+c+a=3 by linarith,show c+a+b=3 by linarith,h] at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]

def gap149 (a b c : ℝ) := (a^2+b^2+c^2)*(a^2*(c^2)*(a^2) + b^2*(a^2)*(b^2) + c^2*(b^2)*(c^2))+(9*(a*b+b*c+c*a)-12*(a^2+b^2+c^2))*a^2*b^2*c^2
private theorem case149_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap149 (x+y+z) (y+z) z := by
  unfold gap149
  rcases le_total y x with h | h
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
private theorem case149_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap149 (y+z) (x+y+z) z := by
  unfold gap149
  ring_nf
  positivity
theorem nonneg149 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap149 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap149 u v w := by
    rcases le_total v u with h | h
    · convert case149_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case149_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap149
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap149
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap149
      ring

theorem p149_note (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    12 ≤ a^2/b^2+b^2/c^2+c^2/a^2+9*(a*b+b*c+c*a)/(a^2+b^2+c^2) := by
  have g := nonneg149 a b c ha.le hb.le hc.le
  unfold gap149 at g
  field_simp
  try rw [le_div_iff₀ (by positivity)]
  linarith only [g]

def gap155 (a b c : ℝ) := ((a*(b+c-a))*(b^2+c*a)*(c^2+a*b) + (b*(c+a-b))*(c^2+a*b)*(a^2+b*c) + (c*(a+b-c))*(a^2+b*c)*(b^2+c*a))
private theorem case155_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap155 (x+y+z) (y+z) z := by
  unfold gap155
  ring_nf
  positivity
private theorem case155_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap155 (y+z) (x+y+z) z := by
  unfold gap155
  ring_nf
  positivity
theorem nonneg155 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap155 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap155 u v w := by
    rcases le_total v u with h | h
    · convert case155_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case155_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap155
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap155
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap155
      ring

theorem p155_note (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (p : 0 < a^2+b*c) (q : 0 < b^2+c*a) (r : 0 < c^2+a*b) :
    0 ≤ a*(b+c-a)/(a^2+b*c)+b*(c+a-b)/(b^2+c*a)+c*(a+b-c)/(c^2+a*b) := by
  have g := nonneg155 a b c ha hb hc
  unfold gap155 at g
  field_simp
  try rw [le_div_iff₀ (by positivity)]
  linarith only [g]

#print axioms VolOneA.p110_counterexamples
#print axioms VolOneA.nonneg1101
#print axioms VolOneA.p1101_note
#print axioms VolOneA.nonneg1103
#print axioms VolOneA.p1103_note
#print axioms VolOneA.nonneg1104
#print axioms VolOneA.p1104_note
#print axioms VolOneA.nonneg139
#print axioms VolOneA.p139_note
#print axioms VolOneA.nonneg145
#print axioms VolOneA.p145_note
#print axioms VolOneA.nonneg149
#print axioms VolOneA.p149_note
#print axioms VolOneA.nonneg155
#print axioms VolOneA.p155_note
