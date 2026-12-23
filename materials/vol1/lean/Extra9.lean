import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
namespace Extra9
open Real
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

theorem note91 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (e : a+b+c=3) :
    3/2 ≤ a/(1+b^3)+b/(1+c^3)+c/(1+a^3) := by
  have j (x y : ℝ) (hx : 0<x) (hy : 0<y) :
      2*x-x*(√y)^3 ≤ 2*(x/(1+y^3)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have m : y^3=((√y)^3)^2 := by rw [← pow_mul,mul_comm (3:ℕ),pow_mul,Real.sq_sqrt hy.le]
    rw [m]
    linarith only [mul_nonneg (show 0≤x*(√y)^3 by positivity) (sq_nonneg ((√y)^3-1))]
  have p := q91 (√b) (√a) (√c) (sqrt_nonneg _) (sqrt_nonneg _) (sqrt_nonneg _)
    (by rw [sq_sqrt ha.le,sq_sqrt hb.le,sq_sqrt hc.le]; linarith)
  rw [sq_sqrt ha.le,sq_sqrt hb.le,sq_sqrt hc.le] at p
  linarith only [j a b ha hb,j b c hb hc,j c a hc ha,p,e]

noncomputable def gap94 (a b c : ℝ) := a^2*(b+c)^2*(c+a)^2+b^2*(c+a)^2*(a+b)^2+c^2*(a+b)^2*(b+c)^2+2*a*b*c*(a+b)*(b+c)*(c+a)-(a+b)^2*(b+c)^2*(c+a)^2
private theorem case94_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap94 (x+y+z) (y+z) z := by
  unfold gap94
  rcases le_total y x with h | h
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
private theorem case94_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap94 (y+z) (x+y+z) z := by
  unfold gap94
  ring_nf
  positivity
theorem nonneg94 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap94 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap94 u v w := by
    rcases le_total v u with h | h
    · convert case94_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case94_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap94
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap94
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap94
      ring

theorem note94 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (p : 0<a+b) (q : 0<b+c) (r : 0<c+a) :
    1 ≤ a^2/(a+b)^2+b^2/(b+c)^2+c^2/(c+a)^2+2*a*b*c/((a+b)*(b+c)*(c+a)) := by
  have m := nonneg94 a b c ha hb hc
  unfold gap94 at m
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg m (show 0≤(a+b)*(b+c)*(c+a) by positivity)]

def gap95 (a b c : ℝ) := (a^3+b^3+c^3)^2 - 2*(a^5*b+b^5*c+c^5*a) - a*b*c*(a^3+b^3+c^3)
private theorem case95_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap95 (x+y+z) (y+z) z := by
  unfold gap95
  rcases le_total y x with h | h
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    rcases le_total z t0 with h | h
    · obtain ⟨t1, ht1, he⟩ := exists_nonneg_add_of_le h
      rw [← he]
      ring_nf
      positivity
    · obtain ⟨t1, ht1, he⟩ := exists_nonneg_add_of_le h
      rw [← he]
      rcases le_total t1 t0 with h | h
      · obtain ⟨t2, ht2, he⟩ := exists_nonneg_add_of_le h
        rw [← he]
        ring_nf
        positivity
      · obtain ⟨t2, ht2, he⟩ := exists_nonneg_add_of_le h
        rw [← he]
        rcases le_total t2 y with h | h
        · obtain ⟨t3, ht3, he⟩ := exists_nonneg_add_of_le h
          rw [← he]
          ring_nf
          positivity
        · obtain ⟨t3, ht3, he⟩ := exists_nonneg_add_of_le h
          rw [← he]
          rcases le_total t3 y with h | h
          · obtain ⟨t4, ht4, he⟩ := exists_nonneg_add_of_le h
            rw [← he]
            ring_nf
            positivity
          · obtain ⟨t4, ht4, he⟩ := exists_nonneg_add_of_le h
            rw [← he]
            rcases le_total y t0 with h | h
            · obtain ⟨t5, ht5, he⟩ := exists_nonneg_add_of_le h
              rw [← he]
              ring_nf
              positivity
            · obtain ⟨t5, ht5, he⟩ := exists_nonneg_add_of_le h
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
      rcases le_total t1 x with h | h
      · obtain ⟨t2, ht2, he⟩ := exists_nonneg_add_of_le h
        rw [← he]
        ring_nf
        positivity
      · obtain ⟨t2, ht2, he⟩ := exists_nonneg_add_of_le h
        rw [← he]
        ring_nf
        positivity
private theorem case95_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap95 (y+z) (x+y+z) z := by
  unfold gap95
  ring_nf
  positivity
theorem nonneg95 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap95 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap95 u v w := by
    rcases le_total v u with h | h
    · convert case95_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case95_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap95
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap95
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap95
      ring
theorem q95 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 2*(a^5*b+b^5*c+c^5*a)+a*b*c*(a^3+b^3+c^3) ≤ (a^3+b^3+c^3)^2 := by
  have g := nonneg95 a b c ha.le hb.le hc.le
  unfold gap95 at g
  linarith only [g]


private theorem cycle95 (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    1 ≤ (y/x)/((z/y)^4+2)+(z/y)/((x/z)^4+2)+(x/z)/((y/x)^4+2) := by
  let S := x^3+y^3+z^3
  have hp : 0<S := by unfold S; positivity
  have j (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
      2*S*b^3-(a*b*c^4+2*a*b^5) ≤ S^2*((b/a)/((c/b)^4+2)) := by
    let D := a*b*c^4+2*a*b^5
    have hd : 0<D := by unfold D; positivity
    rw [show (b/a)/((c/b)^4+2)=b^6/D by unfold D; field_simp; ring,
      ← mul_div_assoc,le_div_iff₀ hd]
    unfold D
    linarith only [sq_nonneg (S*b^3-(a*b*c^4+2*a*b^5))]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  have p := j x y z hx hy hz
  have q := j y z x hy hz hx
  have r := j z x y hz hx hy
  unfold S at *
  linarith only [q95 x z y hx hz hy,p,q,r]

theorem note95 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (_hc : 0<c) (h : a*b*c=1) :
    1 ≤ a/(b^4+2)+b/(c^4+2)+c/(a^4+2) := by
  have l := cycle95 1 a (a*b) (by norm_num) ha (by positivity)
  rwa [div_one,show a*b/a=b by field_simp,show 1/(a*b)=c by rw [div_eq_iff (by positivity)]; linarith] at l
end Extra9

#print axioms Extra9.nonneg91
#print axioms Extra9.q91
#print axioms Extra9.note91
#print axioms Extra9.nonneg94
#print axioms Extra9.note94
#print axioms Extra9.nonneg95
#print axioms Extra9.q95
#print axioms Extra9.note95
