import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 30000000
namespace Extra77
set_option maxRecDepth 20000
noncomputable def gap776 (a b c : ℝ) := 2*((a^7)*(b^6+c^6)*(c^6+a^6) + (b^7)*(c^6+a^6)*(a^6+b^6) + (c^7)*(a^6+b^6)*(b^6+c^6))-((a+b+c))*((a^6+b^6) * (b^6+c^6) * (c^6+a^6))
private theorem case776_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap776 (x+y+z) (y+z) z := by
  unfold gap776
  ring_nf
  positivity
private theorem case776_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap776 (y+z) (x+y+z) z := by
  unfold gap776
  rcases le_total y x with h | h
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    rcases le_total z y with h | h
    · obtain ⟨t1, ht1, he⟩ := exists_nonneg_add_of_le h
      rw [← he]
      ring_nf
      positivity
    · obtain ⟨t1, ht1, he⟩ := exists_nonneg_add_of_le h
      rw [← he]
      rcases le_total y t0 with h | h
      · obtain ⟨t2, ht2, he⟩ := exists_nonneg_add_of_le h
        rw [← he]
        ring_nf
        positivity
      · obtain ⟨t2, ht2, he⟩ := exists_nonneg_add_of_le h
        rw [← he]
        ring_nf
        positivity
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    rcases le_total z x with h | h
    · obtain ⟨t1, ht1, he⟩ := exists_nonneg_add_of_le h
      rw [← he]
      ring_nf
      positivity
    · obtain ⟨t1, ht1, he⟩ := exists_nonneg_add_of_le h
      rw [← he]
      ring_nf
      positivity
theorem nonneg776 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap776 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap776 u v w := by
    rcases le_total v u with h | h
    · convert case776_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case776_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap776
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap776
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap776
      ring
theorem q776 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) : (a+b+c)/2 ≤ (a^7/(a^6+b^6) + b^7/(b^6+c^6) + c^7/(c^6+a^6)) := by
  have g := nonneg776 a b c ha hb hc
  unfold gap776 at g
  have pos (u v : ℝ) (h : 0≤u) (j : 0≤v) (m : 0<u+v) : 0<u^6+v^6 := by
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
noncomputable def gap775 (a b c : ℝ) := 2*((a^6)*(b^5+c^5)*(c^5+a^5) + (b^6)*(c^5+a^5)*(a^5+b^5) + (c^6)*(a^5+b^5)*(b^5+c^5))-((a+b+c))*((a^5+b^5) * (b^5+c^5) * (c^5+a^5))
private theorem case775_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap775 (x+y+z) (y+z) z := by
  unfold gap775
  ring_nf
  positivity
private theorem case775_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap775 (y+z) (x+y+z) z := by
  unfold gap775
  rcases le_total y x with h | h
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
theorem nonneg775 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap775 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap775 u v w := by
    rcases le_total v u with h | h
    · convert case775_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case775_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap775
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap775
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap775
      ring
theorem q775 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) : (a+b+c)/2 ≤ (a^6/(a^5+b^5) + b^6/(b^5+c^5) + c^6/(c^5+a^5)) := by
  have g := nonneg775 a b c ha hb hc
  unfold gap775 at g
  have pos (u v : ℝ) (h : 0≤u) (j : 0≤v) (m : 0<u+v) : 0<u^5+v^5 := by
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
theorem q771 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) : (a^2 + b^2 + c^2)/2 ≤ (a^5/(a^3+b^3) + b^5/(b^3+c^3) + c^5/(c^3+a^3)) := by
  have g := nonneg771 a b c ha hb hc
  unfold gap771 at g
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
theorem q772 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) : (a+b+c)/2 ≤ (a^2/(a^1+b^1) + b^2/(b^1+c^1) + c^2/(c^1+a^1)) := by
  have g := nonneg772 a b c ha hb hc
  unfold gap772 at g
  have pos (u v : ℝ) (h : 0≤u) (j : 0≤v) (m : 0<u+v) : 0<u^1+v^1 := by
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
theorem q773 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) : (a+b+c)/2 ≤ (a^3/(a^2+b^2) + b^3/(b^2+c^2) + c^3/(c^2+a^2)) := by
  have g := nonneg773 a b c ha hb hc
  unfold gap773 at g
  have pos (u v : ℝ) (h : 0≤u) (j : 0≤v) (m : 0<u+v) : 0<u^2+v^2 := by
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
theorem q774 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) : (a+b+c)/2 ≤ (a^5/(a^4+b^4) + b^5/(b^4+c^4) + c^5/(c^4+a^4)) := by
  have g := nonneg774 a b c ha hb hc
  unfold gap774 at g
  have pos (u v : ℝ) (h : 0≤u) (j : 0≤v) (m : 0<u+v) : 0<u^4+v^4 := by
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
theorem q77all (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) (n : ℕ) (hn : n ≤ 6) : (a+b+c)/2 ≤ (a^(n+1)/(a^n+b^n) + b^(n+1)/(b^n+c^n) + c^(n+1)/(c^n+a^n)) := by
  interval_cases n
  · norm_num; ring_nf; exact le_rfl
  · exact q772 a b c ha hb hc hab hbc hca
  · exact q773 a b c ha hb hc hab hbc hca
  · exact q77 a b c ha hb hc hab hbc hca
  · exact q774 a b c ha hb hc hab hbc hca
  · exact q775 a b c ha hb hc hab hbc hca
  · exact q776 a b c ha hb hc hab hbc hca
end Extra77

#print axioms Extra77.nonneg776
#print axioms Extra77.q776
#print axioms Extra77.nonneg775
#print axioms Extra77.q775
#print axioms Extra77.nonneg771
#print axioms Extra77.q771
#print axioms Extra77.nonneg772
#print axioms Extra77.q772
#print axioms Extra77.nonneg773
#print axioms Extra77.q773
#print axioms Extra77.nonneg774
#print axioms Extra77.q774
#print axioms Extra77.nonneg77
#print axioms Extra77.q77
#print axioms Extra77.q77all
