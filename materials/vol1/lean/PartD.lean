import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
open Real Finset
set_option maxHeartbeats 10000000
namespace PartD
noncomputable def gap77 (a b c : ℝ) := 2*((a^4)*(b^3+c^3)*(c^3+a^3) + (b^4)*(c^3+a^3)*(a^3+b^3) + (c^4)*(a^3+b^3)*(b^3+c^3))-((a+b+c))*((a^3+b^3) * (b^3+c^3) * (c^3+a^3))
private theorem case77_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap77 (x+y+z) (y+z) z := by
  unfold gap77
  ring_nf
  positivity
private theorem case77_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap77 (y+z) (x+y+z) z := by
  unfold gap77
  ring_nf
  positivity
theorem nonneg77 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap77 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap77 u v w := by
    rcases le_total v u with h | h
    · convert case77_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case77_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap77
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap77
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap77
      ring
theorem q77 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) : (a+b+c)/2 ≤ (a^4/(a^3+b^3) + b^4/(b^3+c^3) + c^4/(c^3+a^3)) := by
  have g := nonneg77 a b c ha hb hc
  unfold gap77 at g

  have pos (u v : ℝ) (h : 0≤u) (j : 0≤v) (m : 0<u+v) : 0<u^3+v^3 := by
    rcases h.eq_or_lt with l|l
    · have p : 0<v := by linarith
      positivity
    positivity
  have p := pos a b ha hb hab
  have q := pos b c hb hc hbc
  have r := pos c a hc ha hca
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]
noncomputable def gap771 (a b c : ℝ) := 2*((a^5)*(b^3+c^3)*(c^3+a^3) + (b^5)*(c^3+a^3)*(a^3+b^3) + (c^5)*(a^3+b^3)*(b^3+c^3))-((a^2 + b^2 + c^2))*((a^3+b^3) * (b^3+c^3) * (c^3+a^3))
private theorem case771_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap771 (x+y+z) (y+z) z := by
  unfold gap771
  ring_nf
  positivity
private theorem case771_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap771 (y+z) (x+y+z) z := by
  unfold gap771
  ring_nf
  positivity
theorem nonneg771 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap771 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap771 u v w := by
    rcases le_total v u with h | h
    · convert case771_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case771_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap771
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap771
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap771
      ring
theorem q771 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) : (a^2 + b^2 + c^2)/2 ≤ (a^5/(a^3+b^3) + b^5/(b^3+c^3) + c^5/(c^3+a^3)) := by
  have g := nonneg771 a b c ha.le hb.le hc.le
  unfold gap771 at g
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]
noncomputable def gap772 (a b c : ℝ) := 2*((a^2)*(b^1+c^1)*(c^1+a^1) + (b^2)*(c^1+a^1)*(a^1+b^1) + (c^2)*(a^1+b^1)*(b^1+c^1))-((a+b+c))*((a^1+b^1) * (b^1+c^1) * (c^1+a^1))
private theorem case772_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap772 (x+y+z) (y+z) z := by
  unfold gap772
  ring_nf
  positivity
private theorem case772_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap772 (y+z) (x+y+z) z := by
  unfold gap772
  ring_nf
  positivity
theorem nonneg772 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap772 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap772 u v w := by
    rcases le_total v u with h | h
    · convert case772_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case772_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap772
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap772
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap772
      ring
theorem q772 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) : (a+b+c)/2 ≤ (a^2/(a^1+b^1) + b^2/(b^1+c^1) + c^2/(c^1+a^1)) := by
  have g := nonneg772 a b c ha.le hb.le hc.le
  unfold gap772 at g
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]
noncomputable def gap773 (a b c : ℝ) := 2*((a^3)*(b^2+c^2)*(c^2+a^2) + (b^3)*(c^2+a^2)*(a^2+b^2) + (c^3)*(a^2+b^2)*(b^2+c^2))-((a+b+c))*((a^2+b^2) * (b^2+c^2) * (c^2+a^2))
private theorem case773_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap773 (x+y+z) (y+z) z := by
  unfold gap773
  ring_nf
  positivity
private theorem case773_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap773 (y+z) (x+y+z) z := by
  unfold gap773
  ring_nf
  positivity
theorem nonneg773 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap773 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap773 u v w := by
    rcases le_total v u with h | h
    · convert case773_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case773_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap773
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap773
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap773
      ring
theorem q773 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) : (a+b+c)/2 ≤ (a^3/(a^2+b^2) + b^3/(b^2+c^2) + c^3/(c^2+a^2)) := by
  have g := nonneg773 a b c ha.le hb.le hc.le
  unfold gap773 at g
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]
noncomputable def gap774 (a b c : ℝ) := 2*((a^5)*(b^4+c^4)*(c^4+a^4) + (b^5)*(c^4+a^4)*(a^4+b^4) + (c^5)*(a^4+b^4)*(b^4+c^4))-((a+b+c))*((a^4+b^4) * (b^4+c^4) * (c^4+a^4))
private theorem case774_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap774 (x+y+z) (y+z) z := by
  unfold gap774
  ring_nf
  positivity
private theorem case774_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap774 (y+z) (x+y+z) z := by
  unfold gap774
  ring_nf
  positivity
theorem nonneg774 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap774 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap774 u v w := by
    rcases le_total v u with h | h
    · convert case774_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case774_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap774
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap774
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap774
      ring
theorem q774 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) : (a+b+c)/2 ≤ (a^5/(a^4+b^4) + b^5/(b^4+c^4) + c^5/(c^4+a^4)) := by
  have g := nonneg774 a b c ha.le hb.le hc.le
  unfold gap774 at g
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]
noncomputable def gap91 (a b c : ℝ) := (a^2 + b^2 + c^2)^5-27*(a^3*b^2 + b^3*c^2 + c^3*a^2)^2
private theorem case91_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap91 (x+y+z) (y+z) z := by
  unfold gap91
  rcases le_total y x with h | h
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
private theorem case91_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap91 (y+z) (x+y+z) z := by
  unfold gap91
  ring_nf
  positivity
theorem nonneg91 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap91 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap91 u v w := by
    rcases le_total v u with h | h
    · convert case91_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case91_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap91
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap91
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap91
      ring
theorem q91 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a^2+b^2+c^2=3) : (a^3*b^2 + b^3*c^2 + c^3*a^2)≤3 := by
  have g := nonneg91 a b c ha hb hc
  unfold gap91 at g
  rw [h] at g
  nlinarith only [g,sq_nonneg ((a^3*b^2 + b^3*c^2 + c^3*a^2)-3)]
noncomputable def gap92 (a b c : ℝ) := (a+b+c)*(a^2*b^2*(a*c+b^2)^2 + b^2*c^2*(b*a+c^2)^2 + c^2*a^2*(c*b+a^2)^2)-12*(a^3 + b^3 + c^3)*(a*b*c)^2
private theorem case92_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap92 (x+y+z) (y+z) z := by
  unfold gap92
  rcases le_total y x with h | h
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
private theorem case92_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap92 (y+z) (x+y+z) z := by
  unfold gap92
  ring_nf
  positivity
theorem nonneg92 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap92 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap92 u v w := by
    rcases le_total v u with h | h
    · convert case92_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case92_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap92
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap92
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap92
      ring
theorem q92 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) : 12*(a^3 + b^3 + c^3)/(a+b+c) ≤ ((a+b^2/c)^2 + (b+c^2/a)^2 + (c+a^2/b)^2) := by
  have g := nonneg92 a b c ha.le hb.le hc.le
  unfold gap92 at g
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]
noncomputable def gap79 (a b c : ℝ) := -(1*((4*a*b)*((b+c+a)^2+4*a^2)*((c+a+b)^2+4*b^2) + (4*b*c)*((c+a+b)^2+4*b^2)*((a+b+c)^2+4*c^2) + (4*c*a)*((a+b+c)^2+4*c^2)*((b+c+a)^2+4*a^2))-(1)*(((a+b+c)^2+4*c^2) * ((b+c+a)^2+4*a^2) * ((c+a+b)^2+4*b^2)))
private theorem case79_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap79 (x+y+z) (y+z) z := by
  unfold gap79
  ring_nf
  positivity
private theorem case79_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap79 (y+z) (x+y+z) z := by
  unfold gap79
  ring_nf
  positivity
theorem nonneg79 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap79 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap79 u v w := by
    rcases le_total v u with h | h
    · convert case79_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case79_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap79
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap79
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap79
      ring
theorem q79 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a+b+c=2) : (a*b/(1+c^2) + b*c/(1+a^2) + c*a/(1+b^2)) ≤ 1 := by
  have g := nonneg79 a b c ha hb hc
  unfold gap79 at g
  rw [h,show b+c+a=2 by linarith,show c+a+b=2 by linarith] at g
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith only [g]


theorem q81 (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (e : 2*x*y*z=3*x^2+4*y^2+5*z^2) : 36 ≤ 3*x+2*y+z := by
  let A := (3*x+2*y+z)/6
  let B := (3*x^2+4*y^2+5*z^2)/12
  have ha : 0<A := by unfold A; positivity
  have hb : 0<B := by unfold B; positivity
  have l (u : ℝ) (hu : 0<u) : A*(log u-log A) ≤ u-A := by
    have w := log_le_sub_one_of_pos (div_pos hu ha)
    rw [log_div hu.ne' ha.ne',le_sub_iff_add_le,le_div_iff₀ ha] at w
    linarith
  have m (u : ℝ) (hu : 0<u) : B*(2*log u-log B) ≤ u^2-B := by
    have w := log_le_sub_one_of_pos (div_pos (pow_pos hu 2) hb)
    rw [log_div (pow_pos hu 2).ne' hb.ne',log_pow,le_sub_iff_add_le,le_div_iff₀ hb] at w
    norm_num at w
    linarith
  have h1 : 3*log x+2*log y+log z ≤ 6*log A := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [l x hx,l y hy,l z hz,show 6*A=3*x+2*y+z by unfold A; ring]
  have h2 : 3*log x+4*log y+5*log z ≤ 6*log B := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [m x hx,m y hy,m z hz,show 12*B=3*x^2+4*y^2+5*z^2 by unfold B; ring]
  have g : x*y*z ≤ A*B := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (mul_pos hx hy).ne' hz.ne',log_mul hx.ne' hy.ne',log_mul ha.ne' hb.ne']
    linarith only [h1,h2]
  have b : B=x*y*z/6 := by unfold B; linarith
  rw [b] at g
  apply le_of_mul_le_mul_right _ (show 0<x*y*z by positivity)
  unfold A at g
  linarith only [g]

theorem q81_sharp : (2:ℝ)*6*6*6=3*6^2+4*6^2+5*6^2 ∧ (3:ℝ)*6+2*6+6=36 := by norm_num

private theorem pair84 (x y z : ℝ) (hx : x≠0) (hy : y≠0) (hz : z≠0) (hp : 0≤x*y) :
    11/(2*(x+y+z)^2+x^2+y^2+z^2) ≤ 1/x^2+1/y^2+1/z^2 := by
  let t := x+y
  have ht : 0<t^2 := by unfold t; nlinarith [sq_pos_of_ne_zero hx,sq_nonneg y]
  have p : 8/t^2 ≤ 1/x^2+1/y^2 := by
    rw [div_add_div _ _ (pow_ne_zero 2 hx) (pow_ne_zero 2 hy),
      div_le_div_iff₀ ht (by positivity)]
    unfold t
    linarith only [mul_nonneg (sq_nonneg (x-y)) (show 0≤x^2+4*x*y+y^2 by nlinarith)]
  refine le_trans ?_ (add_le_add_right p (1/z^2))
  have v : 0 < 2*(x+y+z)^2+x^2+y^2+z^2 := by positivity
  rw [div_add_div _ _ ht.ne' (pow_ne_zero 2 hz),div_le_div_iff₀ v (by positivity)]
  have r : 0 ≤ (8*z^2+t^2)*(2*(t+z)^2+t^2/2+z^2)-11*t^2*z^2 := by
    linear_combination 24*sq_nonneg (z^2+2/3*z*t-t^2/18) + 4*sq_nonneg (z*t+13/18*t^2) + 55/162*sq_nonneg (t^2)
  unfold t at *
  linarith only [r,mul_nonneg (sq_nonneg (x-y)) (show 0≤8*z^2+(x+y)^2 by positivity)]
theorem q84 (a b c : ℝ) (ha : 2*a-b≠0) (hb : 2*b-c≠0) (hc : 2*c-a≠0) :
    11/(7*(a^2+b^2+c^2)) ≤ 1/(2*a-b)^2+1/(2*b-c)^2+1/(2*c-a)^2 := by
  have aux (x y z : ℝ) (hx : x≠0) (hy : y≠0) (hz : z≠0) :
      11/(2*(x+y+z)^2+x^2+y^2+z^2) ≤ 1/x^2+1/y^2+1/z^2 := by
    rcases le_total 0 (x*y) with h|h
    · exact pair84 x y z hx hy hz h
    rcases le_total 0 (y*z) with j|j
    · convert pair84 y z x hy hz hx j using 1 <;> ring
    have k : 0≤z*x := by
      apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero hy)
      linarith only [mul_nonneg_of_nonpos_of_nonpos h j]
    convert pair84 z x y hz hx hy k using 1 <;> ring
  rw [show 7*(a^2+b^2+c^2)=2*((2*a-b)+(2*b-c)+(2*c-a))^2+(2*a-b)^2+(2*b-c)^2+(2*c-a)^2 by ring]
  exact aux _ _ _ ha hb hc

theorem q891 (a b c : ℝ) : 2*(a^3*b+b^3*c+c^3*a) ≤
    a^4+b^4+c^4+a*b^3+b*c^3+c*a^3 := by
  linarith only [sq_nonneg (a^2-a*b+a*c-c^2),sq_nonneg (b^2-b*c+b*a-a^2),
    sq_nonneg (c^2-c*a+c*b-b^2)]
theorem q892 (a b c : ℝ) (h : a^2+b^2+c^2+a*b+b*c+c*a=6) :
    a^3*b+b^3*c+c^3*a+a*b*c*(a+b+c) ≤ 6 := by
  linarith only [congrArg (fun t : ℝ => t^2) h,sq_nonneg (a^2-2*a*b+2*a*c-c^2),
    sq_nonneg (b^2-2*b*c+2*b*a-a^2),sq_nonneg (c^2-2*c*a+2*c*b-b^2)]
theorem q893 (a b c : ℝ) :
    2*(a^3*b+b^3*c+c^3*a) ≤ a^4+b^4+c^4+1/3*(a*b+b*c+c*a)^2 := by
  linarith only [sq_nonneg ((a-b)^2+2*c*(a-c)),sq_nonneg ((b-c)^2+2*a*(b-a)),
    sq_nonneg ((c-a)^2+2*b*(c-b))]

theorem q893_sharp (k : ℝ) (h : ∀ a b c : ℝ,
    (1+3*k)*(a^3*b+b^3*c+c^3*a) ≤ a^4+b^4+c^4+k*(a*b+b*c+c*a)^2) : k≤1/3 := by
  let f := fun t : ℝ => t^3-8*t^2+4*t+8
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (show (1:ℝ)≤2 by norm_num)
    (show ContinuousOn f (Set.Icc 1 2) by unfold f; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (f 2) (f 1) by norm_num [f])
  change t^3-8*t^2+4*t+8=0 at he
  let a := 1-t^2/2
  let b := a+t
  have p : (a-b)^2+2*(a-1)=0 := by unfold b a; ring
  have q : (b-1)^2+2*a*(b-a)=0 := by unfold b a; linear_combination t*he/4
  have r : (1-a)^2+2*b*(1-b)=0 := by linarith only [p,q]
  have e : 2*(a^3*b+b^3+a)=a^4+b^4+1+1/3*(a*b+b+a)^2 := by
    linear_combination -((a-b)^2+2*(a-1))/6*p-((b-1)^2+2*a*(b-a))/6*q-((1-a)^2+2*b*(1-b))/6*r
  have j : 0<3*(a^3*b+b^3+a)-(a*b+b+a)^2 := by
    have w : 0<(b-a)^2 := sq_pos_of_ne_zero (by unfold b; linarith [ht.1])
    linear_combination -3/2*e + 3/4*sq_nonneg (a^2-b^2) + 3/4*sq_nonneg (b^2-1) + 3/4*sq_nonneg (1-a^2) + 1/2*sq_nonneg (a*b-b) + 1/2*w + 1/2*sq_nonneg (a-a*b)
  apply le_of_mul_le_mul_left _ j
  linear_combination h a b 1 - e

private theorem sort4 (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (sw1 : ∀ a b c d, F a b c d = F b a c d)
    (sw2 : ∀ a b c d, F a b c d = F a c b d)
    (sw3 : ∀ a b c d, F a b c d = F a b d c)
    (ok : ∀ x y z w : ℝ, 0≤x → 0≤y → 0≤z → 0≤w →
      0 ≤ F (x+y+z+w) (y+z+w) (z+w) w)
    (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    0 ≤ F a b c d := by
  have h0 (p q r s : ℝ) (e : q≤p) (f : r≤q) (g : s≤r) (h : 0≤s) : 0≤F p q r s := by
    convert ok (p-q) (q-r) (r-s) s (sub_nonneg.mpr e) (sub_nonneg.mpr f)
      (sub_nonneg.mpr g) h using 2
    all_goals ring
  have h1 (p q r s : ℝ) (e : r≤p) (f : r≤q) (g : s≤r) (h : 0≤s) : 0≤F p q r s := by
    rcases le_total p q with l|l
    · rw [sw1]; exact h0 _ _ _ _ l e g h
    exact h0 _ _ _ _ l f g h
  have h2 (p q r s : ℝ) (e : q≤p) (f : s≤p) (g : s≤q) (i : s≤r) (h : 0≤s) : 0≤F p q r s := by
    rcases le_total q r with l|l
    · rw [sw2]; exact h1 _ _ _ _ e l g h
    exact h1 _ _ _ _ (l.trans e) l i h
  have h3 (p q r s : ℝ) (f : s≤p) (g : s≤q) (i : s≤r) (h : 0≤s) : 0≤F p q r s := by
    rcases le_total p q with l|l
    · rw [sw1]; exact h2 _ _ _ _ l g f i h
    exact h2 _ _ _ _ l f g i h
  have h4 (p q r s : ℝ) (f : r≤p) (g : r≤q) (i : 0≤r) (h : 0≤s) : 0≤F p q r s := by
    rcases le_total r s with l|l
    · rw [sw3]; exact h3 _ _ _ _ f g l i
    exact h3 _ _ _ _ (l.trans f) (l.trans g) l h
  have h5 (p q r s : ℝ) (f : q≤p) (g : 0≤q) (i : 0≤r) (h : 0≤s) : 0≤F p q r s := by
    rcases le_total q r with l|l
    · rw [sw2]; exact h4 _ _ _ _ f l g h
    exact h4 _ _ _ _ (l.trans f) l i h
  rcases le_total a b with l|l
  · rw [sw1]; exact h5 _ _ _ _ l ha hc hd
  exact h5 _ _ _ _ l hb hc hd

private theorem sort3 (F : ℝ → ℝ → ℝ → ℝ)
    (sw1 : ∀ a b c, F a b c = F b a c)
    (sw2 : ∀ a b c, F a b c = F a c b)
    (ok : ∀ x y z : ℝ, 0≤x → 0≤y → 0≤z → 0 ≤ F (x+y+z) (y+z) z)
    (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ F a b c := by
  have h0 (p q r : ℝ) (e : q≤p) (f : r≤q) (g : 0≤r) : 0≤F p q r := by
    convert ok (p-q) (q-r) r (sub_nonneg.mpr e) (sub_nonneg.mpr f) g using 2
    all_goals ring
  have h1 (p q r : ℝ) (e : r≤p) (f : r≤q) (g : 0≤r) : 0≤F p q r := by
    rcases le_total p q with l|l
    · rw [sw1]; exact h0 _ _ _ l e g
    exact h0 _ _ _ l f g
  have h2 (p q r : ℝ) (e : q≤p) (f : 0≤q) (g : 0≤r) : 0≤F p q r := by
    rcases le_total q r with l|l
    · rw [sw2]; exact h1 _ _ _ e l f
    exact h1 _ _ _ (l.trans e) l g
  rcases le_total a b with l|l
  · rw [sw1]; exact h2 _ _ _ l ha hc
  exact h2 _ _ _ l hb hc

theorem ex721 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    a*b*(a+b)+b*c*(b+c)+c*a*(c+a) ≤ a^3+b^3+c^3+3*a*b*c := by
  apply sub_nonneg.mp
  exact sort3 (fun a b c => a^3+b^3+c^3+3*a*b*c-(a*b*(a+b)+b*c*(b+c)+c*a*(c+a)))
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc

private theorem p86 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ (a+b+c)^5-2*((b+c)^3*(4*a^2+b*c) + (c+a)^3*(4*b^2+c*a) + (a+b)^3*(4*c^2+a*b)) := by
  exact sort3 (fun a b c => (a+b+c)^5-2*((b+c)^3*(4*a^2+b*c) + (c+a)^3*(4*b^2+c*a) + (a+b)^3*(4*c^2+a*b)))
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc


private theorem tm86 (t u s : ℝ) (ht : 0≤t) (hu : 0<u) (hs : 0<s) :
    6*t*s^4-8*t^3*u ≤ 2*s^6*(1/√u) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [show 0≤(2*t*√u-s^2)^2*(2*t*√u+2*s^2) by positivity,
    congrArg (fun x : ℝ => 8*t^3*√u*x) (sq_sqrt hu.le)]
theorem q86 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (p : 0<4*a^2+b*c) (q : 0<4*b^2+c*a) (r : 0<4*c^2+a*b) :
    4/(a+b+c) ≤ (1/√(4*a^2+b*c) + 1/√(4*b^2+c*a) + 1/√(4*c^2+a*b)) := by
  have h : 0<a+b+c := by
    apply lt_of_not_ge
    intro w
    have e : a=0 := by linarith
    have f : b=0 := by linarith
    simp [e,f] at p
  rw [div_le_iff₀ h]
  apply le_of_mul_le_mul_left _ (show 0 < (a+b+c)^5 by positivity)
  linarith only [tm86 (b+c) _ _ (by positivity) p h,tm86 (c+a) _ _ (by positivity) q h,
    tm86 (a+b) _ _ (by positivity) r h,p86 a b c ha hb hc]
private theorem p87 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ (((a^2+4*b^2+4*c^2)) * ((b^2+4*c^2+4*a^2)) * ((c^2+4*a^2+4*b^2)))-9*(a^2 + b^2 + c^2)*(a*b*(c^2+4*a^2+4*b^2) + b*c*(a^2+4*b^2+4*c^2) + c*a*(b^2+4*c^2+4*a^2)) := by
  exact sort3 (fun a b c => (((a^2+4*b^2+4*c^2)) * ((b^2+4*c^2+4*a^2)) * ((c^2+4*a^2+4*b^2)))-9*(a^2 + b^2 + c^2)*(a*b*(c^2+4*a^2+4*b^2) + b*c*(a^2+4*b^2+4*c^2) + c*a*(b^2+4*c^2+4*a^2)))
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc


private theorem tm87 (r A B S : ℝ) (hr : 0≤r) (ha : 0<A) (hb : 0<B) (hs : 0<S) :
    2*√(r/B) ≤ A/(9*S)+9*S*r/(A*B) := by
  have e : √(r/B)^2*B=r := by rw [sq_sqrt (by positivity)]; field_simp
  rw [div_add_div _ _ (by positivity) (by positivity),le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg hb.le (sq_nonneg (9*S*√(r/B)-A)),
    congrArg (fun x : ℝ => x*S^2) e]
theorem q87 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : 0<a^2+b^2+c^2) :
    (√(a*b/(4*a^2+b^2+4*c^2)) + √(b*c/(4*b^2+c^2+4*a^2)) + √(c*a/(4*c^2+a^2+4*b^2))) ≤ 1 := by
  let A := a^2+4*b^2+4*c^2
  let B := b^2+4*c^2+4*a^2
  let C := c^2+4*a^2+4*b^2
  let S := a^2+b^2+c^2
  have p : 0<A := by unfold A; nlinarith
  have q : 0<B := by unfold B; nlinarith
  have r : 0<C := by unfold C; nlinarith
  have t : 0<S := h
  have u : 9*S*(a*b)/(A*B)+9*S*(b*c)/(B*C)+9*S*(c*a)/(C*A) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < A*B*C by positivity)
    rw [mul_add (A*B*C),mul_add (A*B*C)]
    rw [show A*B*C*(9*S*(a*b)/(A*B))=9*S*(a*b)*C by field_simp; ring,
      show A*B*C*(9*S*(b*c)/(B*C))=9*S*(b*c)*A by field_simp; ring,
      show A*B*C*(9*S*(c*a)/(C*A))=9*S*(c*a)*B by field_simp; ring]
    unfold S A B C
    linarith only [p87 a b c ha hb hc]
  have v : A/(9*S)+B/(9*S)+C/(9*S)=1 := by
    rw [← add_div,← add_div,div_eq_iff (by positivity)]
    unfold A B C S
    ring
  rw [show 4*a^2+b^2+4*c^2=B by unfold B; ring,show 4*b^2+c^2+4*a^2=C by unfold C; ring,
    show 4*c^2+a^2+4*b^2=A by unfold A; ring]
  linarith only [u,v,tm87 _ _ _ _ (mul_nonneg ha hb) p q t,tm87 _ _ _ _ (mul_nonneg hb hc) q r t,
    tm87 _ _ _ _ (mul_nonneg hc ha) r p t]


private theorem dispersion (p : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n,∑ j ∈ range i,(p i-p j)^2) =
    n*(∑ i ∈ range n,p i^2)-(∑ i ∈ range n,p i)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ,sum_range_succ,Nat.cast_succ]
    simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,← mul_sum]
    ring

private theorem cuts (p : ℕ → ℝ) (S : Finset ℕ) (n : ℕ) :
    |(∑ i ∈ range n,if i∈S then p (i+1)-p i else 0) - (if n∈S then p n else 0)| ≤
      ∑ i ∈ range (n+1), |p i| := by
  induction n with
  | zero => by_cases h : 0∈S <;> simp [h]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ (fun i => |p i|) (n+1)]
    have t (x y : ℝ) : |x+y| ≤ |x|+|y| := abs_add_le _ _
    by_cases e : n∈S <;> by_cases f : n+1∈S <;> simp only [e,f,if_true,if_false] at ih ⊢
    · rw [show ∀ a b c : ℝ,a+(b-c)-b=a-c by intros; ring]
      linarith [abs_nonneg (p (n+1))]
    · rw [sub_zero,show ∀ a b c : ℝ,a+(b-c)=a-c+b by intros; ring]
      exact le_trans (t _ _) (add_le_add_right ih _)
    · rw [add_zero,sub_eq_add_neg]
      rw [sub_zero] at ih
      exact le_trans (t _ _) (by rw [abs_neg]; exact add_le_add_right ih _)
    · rw [add_zero]
      linarith [abs_nonneg (p (n+1))]

theorem q93 (n : ℕ) (a : ℕ → ℝ) (S : Finset ℕ) (hs : S ⊆ range n) :
    (∑ i ∈ S,a i)^2 ≤ ∑ i ∈ range (n+1),∑ j ∈ range i,(∑ k ∈ Ico j i,a k)^2 := by
  let b := fun i => ∑ j ∈ range i,a j
  let m := (∑ i ∈ range (n+1),b i)/((n:ℝ)+1)
  let p := fun i => b i-m
  have e : (∑ i ∈ range (n+1),p i)=0 := by
    unfold p
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
    unfold m
    rw [mul_div_cancel₀ _ (by positivity),sub_self]
  have d (i j : ℕ) (h : j ≤ i) : (∑ k ∈ Ico j i,a k)=p i-p j := by
    unfold p b
    linarith only [sum_range_add_sum_Ico a h]
  have r : ∑ i ∈ range (n+1),∑ j ∈ range i,(∑ k ∈ Ico j i,a k)^2 =
      ∑ i ∈ range (n+1),∑ j ∈ range i,(p i-p j)^2 := by
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j hj => ?_))
    rw [d i j (mem_range.mp hj).le]
  rw [r,dispersion,e,zero_pow (by decide : 2≠0),sub_zero]
  have y := cuts p S n
  have u : n∉S := fun h => (Nat.lt_irrefl n) (mem_range.mp (hs h))
  have v (i : ℕ) : p (i+1)-p i = a i := by simp [p,b,sum_range_succ]
  simp_rw [v,if_neg u,sub_zero] at y
  rw [← sum_filter,show (range n).filter (fun i => i∈S)=S by ext i; simp; exact fun h => mem_range.mp (hs h)] at y
  have z := dispersion (fun i => |p i|) (n+1)
  have l : 0 ≤ ∑ i ∈ range (n+1), ∑ j ∈ range i,(|p i|-|p j|)^2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  simp only [sq_abs] at z
  have w := pow_le_pow_left₀ (abs_nonneg _) y 2
  rw [sq_abs] at w
  linarith only [l,z,w]


private theorem lifting (x k : ℝ) (hx : 0≤x) (hk : 2≤k) (n : ℕ) (hn : 2≤n) :
    ((k+x^2)/(k+1))^((n:ℝ)/2) ≤ (k+x^n)/(k+1) := by
  have p : 0<k := by linarith
  have q : 1≤(n:ℝ)/2 := by have : (2:ℝ)≤n := by exact_mod_cast hn
                           linarith
  have l := (convexOn_rpow q).2 (show (1:ℝ)∈Set.Ici 0 by simp)
    (show x^2∈Set.Ici (0:ℝ) from sq_nonneg x) (show 0≤k/(k+1) by positivity)
    (show 0≤1/(k+1) by positivity) (by field_simp)
  simp only [smul_eq_mul,mul_one,one_rpow] at l
  rw [← Real.rpow_two,← Real.rpow_mul hx,show (2:ℝ)*(n/2)=n by ring,rpow_natCast] at l
  convert l using 1
  · congr 1; field_simp
  · ring

theorem transfer90 (a b c d k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hk : 2≤k) (n : ℕ) (hn : 2≤n)
    (h : (k+1)^4≤(k+a^2)*(k+b^2)*(k+c^2)*(k+d^2)) :
    (k+1)^4≤(k+a^n)*(k+b^n)*(k+c^n)*(k+d^n) := by
  have p : 0<k := by linarith
  have m := mul_le_mul (mul_le_mul (mul_le_mul (lifting a k ha hk n hn)
      (lifting b k hb hk n hn) (by positivity) (by positivity))
      (lifting c k hc hk n hn) (by positivity) (by positivity))
      (lifting d k hd hk n hn) (by positivity) (by positivity)
  rw [← mul_rpow (by positivity) (by positivity),← mul_rpow (by positivity) (by positivity),
    ← mul_rpow (by positivity) (by positivity)] at m
  simp only [div_mul_div_comm] at m
  have q : (k+1)*(k+1)*(k+1)*(k+1)=(k+1)^4 := by ring
  rw [q] at m
  have v := le_trans (Real.one_le_rpow (one_le_div (by positivity) |>.mpr h)
    (show (0:ℝ)≤n/2 by positivity)) m
  exact (one_le_div (by positivity)).mp v

theorem q85_two (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    3*(a^2+b^2+c^2)≤(a*b/c+b*c/a+c*a/b)^2 := by
  have e : 3*(a^2+b^2+c^2)*(a*b*c)^2≤(a^2*b^2+b^2*c^2+c^2*a^2)^2 := by
    linarith only [sq_nonneg (a^2*b^2-b^2*c^2),sq_nonneg (b^2*c^2-c^2*a^2),
      sq_nonneg (c^2*a^2-a^2*b^2)]
  rw [show a*b/c+b*c/a+c*a/b=(a^2*b^2+b^2*c^2+c^2*a^2)/(a*b*c) by field_simp; ring,
    div_pow,le_div_iff₀ (by positivity)]
  exact e

theorem q85_counterexample : ((1:ℝ)*1/3+1*3/1+3*1/1)^3 < 9*(1^3+1^3+3^3) := by norm_num

theorem q85_three (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a*b*c*(a^3+b^3+c^3)≤a^3*b^3+b^3*c^3+c^3*a^3) :
    9*(a^3+b^3+c^3)≤(a*b/c+b*c/a+c*a/b)^3 := by
  let u := ((a^3+b^3+c^3)/3)^((3:ℝ)⁻¹)
  have q : 0<u := rpow_pos_of_pos (by positivity) _
  have e : u^3=(a^3+b^3+c^3)/3 := rpow_inv_natCast_pow (by positivity) (by decide : (3:ℕ)≠0)

  have aux (x y : ℝ) (hx : 0<x) (hy : 0<y) :
      3*u*x*y ≤ x^2*y+x*y^2+u^3 := by
    have z := log_le_sub_one_of_pos (div_pos hx q)
    have w := log_le_sub_one_of_pos (div_pos hy q)
    have g := log_le_sub_one_of_pos (div_pos (pow_pos q 2) (mul_pos hx hy))
    rw [log_div hx.ne' q.ne'] at z
    rw [log_div hy.ne' q.ne'] at w
    rw [log_div (pow_pos q 2).ne' (mul_pos hx hy).ne',log_mul hx.ne' hy.ne',log_pow] at g
    norm_num at g
    have l : 3≤x/u+y/u+u^2/(x*y) := by linarith only [z,w,g]
    rw [← add_div,div_add_div _ _ q.ne' (mul_pos hx hy).ne',le_div_iff₀ (by positivity)] at l
    linarith only [l]
  have v : 3*u*a*b*c ≤ a^2*b^2+b^2*c^2+c^2*a^2 := by
    apply le_of_mul_le_mul_left _ (show 0<a*b+b*c+c*a by positivity)
    have f : 3*u*(a*b+b*c+c*a)≤(a+b+c)*(a^2+b^2+c^2) := by
      linarith only [aux a b ha hb,aux b c hb hc,aux c a hc ha,e]
    linarith only [mul_le_mul_of_nonneg_left f (show 0≤a*b*c by positivity),h]
  have r : 3*u ≤ a*b/c+b*c/a+c*a/b := by
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith only [v]
  linarith only [pow_le_pow_left₀ (show 0≤3*u by positivity) r 3,e]

noncomputable def gap78 (a b c : ℝ) := 3*((a^6+2*a^3*b^3)*((b^4+b^2*c^2+c^4))*((c^4+c^2*a^2+a^4)) + (b^6+2*b^3*c^3)*((c^4+c^2*a^2+a^4))*((a^4+a^2*b^2+b^4)) + (c^6+2*c^3*a^3)*((a^4+a^2*b^2+b^4))*((b^4+b^2*c^2+c^4)))-((a+b+c)^2)*(((a^4+a^2*b^2+b^4)) * ((b^4+b^2*c^2+c^4)) * ((c^4+c^2*a^2+a^4)))
private theorem case78_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap78 (x+y+z) (y+z) z := by
  unfold gap78
  ring_nf
  positivity
private theorem case78_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap78 (y+z) (x+y+z) z := by
  unfold gap78
  ring_nf
  positivity
theorem nonneg78 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap78 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap78 u v w := by
    rcases le_total v u with h | h
    · convert case78_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case78_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap78
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap78
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap78
      ring

private theorem rearrange (a b c x y z : ℝ)
    (h : x≤y → b≤a) (j : y≤z → c≤b) (k : z≤x → a≤c)
    (h' : y≤x → a≤b) (j' : z≤y → b≤c) (k' : x≤z → c≤a) :
    a*x+b*y+c*z ≤ a*y+b*z+c*x := by
  have aux (A B C X Y Z : ℝ) (p : X≤Y) (q : X≤Z) (r : B≤A)
      (s : C≤A) (u : Y≤Z → C≤B) (v : Z≤Y → B≤C) : A*X+B*Y+C*Z ≤ A*Y+B*Z+C*X := by
    rcases le_total Y Z with e|e
    · linarith only [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr p),
        mul_nonneg (sub_nonneg.mpr (u e)) (sub_nonneg.mpr q)]
    linarith only [mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr p),
      mul_nonneg (sub_nonneg.mpr (v e)) (sub_nonneg.mpr e)]
  rcases le_total x y with p|p
  · rcases le_total x z with q|q
    · exact aux a b c x y z p q (h p) (k' q) j j'
    linarith only [aux c a b z x y q (q.trans p) (k q) (j' (q.trans p)) h h']
  rcases le_total y z with q|q
  · linarith only [aux b c a y z x q p (j q) (h' p) k k']
  linarith only [aux c a b z x y (q.trans p) q (k (q.trans p)) (j' q) h h']

private theorem ord78 (a b c U V : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hu : 0<U) (hv : 0<V) (eu : U^2=a^4+a^2*b^2+b^4)
    (ev : V^2=b^4+b^2*c^2+c^4) (e : 1/U ≤ 1/V) :
    b^3*c^3/V ≤ a^3*b^3/U := by
  have f := (one_div_le_one_div hu hv).mp e
  have g : c≤a := by
    apply le_of_not_gt
    intro j
    linarith only [eu,ev,pow_le_pow_left₀ hv.le f 2,pow_lt_pow_left₀ j ha.le (by decide : (4:ℕ)≠0),
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ j ha.le (by decide : (2:ℕ)≠0)) (sq_pos_of_ne_zero hb.ne')]
  rw [div_le_div_iff₀ hv hu]
  apply le_of_mul_le_mul_left _ (show 0<b^3*c^3*U+a^3*b^3*V by positivity)
  have q : 0 ≤ (a^3*b^3*V)^2-(b^3*c^3*U)^2 := by
    rw [mul_pow,mul_pow _ U,eu,ev]
    obtain ⟨t,ht,et⟩ := exists_nonneg_add_of_le g
    rw [← et]
    ring_nf
    positivity
  linarith only [q]

private theorem q78aux (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (U V W : ℝ) (hu : 0<U) (hv : 0<V) (hw : 0<W)
    (eu : U^2=a^4+a^2*b^2+b^4) (ev : V^2=b^4+b^2*c^2+c^4)
    (ew : W^2=c^4+c^2*a^2+a^4) :
    (a+b+c)/√3 ≤ a^3/U+b^3/V+c^3/W := by
  have e := rearrange (a^3*b^3/U) (b^3*c^3/V) (c^3*a^3/W) (1/U) (1/V) (1/W)
    (ord78 a b c U V ha hb hc hu hv eu ev)
    (ord78 b c a V W hb hc ha hv hw ev ew)
    (ord78 c a b W U hc ha hb hw hu ew eu)
    (by intro q; convert ord78 c b a V U hc hb ha hv hu (by linarith) (by linarith) q using 1 <;> ring)
    (by intro q; convert ord78 a c b W V ha hc hb hw hv (by linarith) (by linarith) q using 1 <;> ring)
    (by intro q; convert ord78 b a c U W hb ha hc hu hw (by linarith) (by linarith) q using 1 <;> ring)
  have g := nonneg78 a b c ha.le hb.le hc.le
  unfold gap78 at g
  rw [show a^4+a^2*b^2+b^4=U^2 from eu.symm,show b^4+b^2*c^2+c^4=V^2 from ev.symm,
    show c^4+c^2*a^2+a^4=W^2 from ew.symm] at g
  have l : (a+b+c)^2 ≤ 3*((a^6+2*a^3*b^3)/U^2+(b^6+2*b^3*c^3)/V^2+(c^6+2*c^3*a^3)/W^2) := by
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith only [g]
  apply le_of_mul_le_mul_left _ (show 0 < (a+b+c)/√3+(a^3/U+b^3/V+c^3/W) by positivity)
  have v : ((a+b+c)/√3)^2=(a+b+c)^2/3 := by rw [div_pow,sq_sqrt (by norm_num)]
  linear_combination 2*e+l/3+v

theorem q78 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (√a+√b+√c)/√3 ≤ √(a^3/(a^2+a*b+b^2))+√(b^3/(b^2+b*c+c^2))+√(c^3/(c^2+c*a+a^2)) := by
  have aux (x y : ℝ) (hx : 0<x) (hy : 0<y) :
      √(x^2+x*y+y^2)^2=√x^4+√x^2*√y^2+√y^4 := by
    rw [sq_sqrt (by positivity),show √x^4=(√x^2)^2 by ring,show √y^4=(√y^2)^2 by ring,
      sq_sqrt hx.le,sq_sqrt hy.le]
  have g := q78aux _ _ _ (sqrt_pos.mpr ha) (sqrt_pos.mpr hb) (sqrt_pos.mpr hc)
    _ _ _ (by positivity) (by positivity) (by positivity)
    (aux a b ha hb) (aux b c hb hc) (aux c a hc ha)
  have pow3 (u : ℝ) (p : 0<u) : √(u^3)=√u^3 := by
    have e : (√u^3)^2=u^3 := by rw [← pow_mul,mul_comm (3:ℕ) 2,pow_mul,sq_sqrt p.le]
    exact (congrArg Real.sqrt e).symm.trans (by rw [sqrt_sq (by positivity)])
  rw [sqrt_div (by positivity),sqrt_div (by positivity),sqrt_div (by positivity),
    pow3 a ha,pow3 b hb,pow3 c hc]
  exact g


private theorem pair82 (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    2*√2/√(x+y) ≤ 1/√x+1/√y := by
  rw [div_add_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  have p : 2*√2*√x*√y ≤ (√x+√y)*√(x+y) := by
    apply le_of_mul_le_mul_left _ (show 0<2*√2*√x*√y+(√x+√y)*√(x+y) by positivity)
    have e : (2*√2*√x*√y)^2 ≤ ((√x+√y)*√(x+y))^2 := by
      rw [mul_pow _ (√(x+y)),sq_sqrt (by positivity)]
      have q : x+y=√x^2+√y^2 := by rw [sq_sqrt hx.le,sq_sqrt hy.le]
      rw [q]
      linarith only [show 0≤(√x-√y)^2*(√x^2+4*√x*√y+√y^2) by positivity,
        congrArg (fun t : ℝ => t*√x^2*√y^2) (sq_sqrt (show (0:ℝ)≤2 by norm_num))]
    linarith only [e]
  linarith only [p]

private theorem q82aux (a b c : ℝ) (hc : 0≤c) (hb : 0<b) (ab : b≤a) (bc : c≤b) :
    2*√2/√(a*b+b*c+c*a) ≤ 1/√(a^2+b*c)+1/√(b^2+c*a)+1/√(c^2+a*b) := by
  have ha := hb.trans_le ab
  let X := a^2+b*c
  let M := a*b+b*c+c*a
  let N := (b^2+c*a)+(c^2+a*b)
  let D := b^2-b*c+c^2
  have xp : 0<X := by unfold X; positivity
  have mp : 0<M := by unfold M; positivity
  have np : 0<N := by unfold N; positivity
  have dp : 0≤D := by unfold D; nlinarith [sq_nonneg (b-c)]
  have e : N=M+D := by unfold M N D; ring
  have f : 2*D≤N := by unfold D N; nlinarith
  have g : D≤b^2 := by unfold D; nlinarith
  have j : b*√X≤M := by
    apply le_of_mul_le_mul_left _ (show 0<b*√X+M by positivity)
    have t : (b*√X)^2≤M^2 := by
      rw [mul_pow,sq_sqrt xp.le]
      unfold X M
      obtain ⟨v,hv,h⟩ := exists_nonneg_add_of_le ab
      rw [← h]
      apply sub_nonneg.mp
      ring_nf
      positivity
    linarith only [t]
  have w : √2*D ≤ b*√N := by
    apply le_of_mul_le_mul_left _ (show 0<√2*D+b*√N by positivity)
    have t : (√2*D)^2≤(b*√N)^2 := by
      rw [mul_pow,mul_pow,sq_sqrt (by norm_num),sq_sqrt np.le]
      linarith only [mul_le_mul_of_nonneg_left f dp,mul_le_mul_of_nonneg_right g np.le]
    linarith only [t]
  have z : 2*√2*(√N-√M)*√X ≤ √M*√N := by
    apply le_of_mul_le_mul_right _ (show 0<√N+√M by positivity)
    have q : (√N-√M)*(√N+√M)=D := by linarith only [sq_sqrt mp.le,sq_sqrt np.le,e]
    have v := sqrt_le_sqrt (show M≤N by linarith)
    linarith only [congrArg (fun u : ℝ => 2*√2*u*√X) q,
      mul_le_mul_of_nonneg_right w (sqrt_nonneg X),
      mul_le_mul_of_nonneg_right j (sqrt_nonneg N),
      congrArg (fun u : ℝ => u*√N) (sq_sqrt mp.le),
      mul_le_mul_of_nonneg_left v (show 0≤√M*√N by positivity)]
  have l : 2*√2/√M ≤ 1/√X+2*√2/√N := by
    rw [div_add_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [z]
  rw [add_assoc (1/√(a^2+b*c))]
  exact le_trans l (add_le_add_left (pair82 (b^2+c*a) (c^2+a*b) (by positivity) (by positivity)) _)

theorem q82 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) : 2*√2/√(a*b+b*c+c*a) ≤ (1/√(a^2+b*c) + 1/√(b^2+c*a) + 1/√(c^2+a*b)) := by
  rcases le_total a b with h|h
  · rcases le_total b c with j|j
    · convert q82aux c b a ha (by linarith) j h using 1 <;> ring
    rcases le_total a c with k|k
    · convert q82aux b c a ha (by linarith) j k using 1 <;> ring
    convert q82aux b a c hc (by linarith) h k using 1 <;> ring
  rcases le_total a c with j|j
  · convert q82aux c a b hb (by linarith) j h using 1 <;> ring
  rcases le_total b c with k|k
  · convert q82aux a c b hb (by linarith) j k using 1 <;> ring
  exact q82aux a b c hc (by linarith) h k

end PartD

#print axioms PartD.nonneg77
#print axioms PartD.q77
#print axioms PartD.nonneg771
#print axioms PartD.q771
#print axioms PartD.nonneg772
#print axioms PartD.q772
#print axioms PartD.nonneg773
#print axioms PartD.q773
#print axioms PartD.nonneg774
#print axioms PartD.q774
#print axioms PartD.nonneg91
#print axioms PartD.q91
#print axioms PartD.nonneg92
#print axioms PartD.q92
#print axioms PartD.nonneg79
#print axioms PartD.q79
#print axioms PartD.q81
#print axioms PartD.q81_sharp
#print axioms PartD.q84
#print axioms PartD.q891
#print axioms PartD.q892
#print axioms PartD.q893
#print axioms PartD.q893_sharp
#print axioms PartD.ex721
#print axioms PartD.q86
#print axioms PartD.q87
#print axioms PartD.q93
#print axioms PartD.transfer90
#print axioms PartD.q85_two
#print axioms PartD.q85_counterexample
#print axioms PartD.q85_three
#print axioms PartD.nonneg78
#print axioms PartD.q78
#print axioms PartD.q82
