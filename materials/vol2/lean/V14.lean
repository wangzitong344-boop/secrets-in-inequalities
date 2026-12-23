import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
namespace V1

private theorem cyclicGap (G : ℝ → ℝ → ℝ → ℝ)
    (rot : ∀ a b c, G a b c = G b c a)
    (up : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ G (x+y+z) (y+z) z)
    (dn : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ G (y+z) (x+y+z) z)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ G a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ G u v w := by
    rcases le_total v u with h | h
    · convert up (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert dn (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · rw [← rot c a b]
      exact aux c a b hb j (j.trans h)
  · rcases le_total a b with j | j
    · rw [rot]
      exact aux b c a ha j h
    · rw [← rot c a b]
      exact aux c a b hb (j.trans h) j

private theorem paired (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b)
    (hbc : 0<b+c) (hca : 0<c+a) :
    0<a*b+b*c+c*a ∧ 0<a^2+b*c ∧ 0<2*a^2+b*c ∧ 0<a^2+b^2 ∧ 0<a^3+b^3 ∧
    0<a^2-a*b+b^2 ∧ 0<2*a^2-a*b+2*b^2 ∧ 0<a^2+b^2+c^2 ∧ 0<a^3+b^3+c^3 := by
  have h : 0 < a^2+b^2 := by
    rcases ha.eq_or_lt with h|h
    · have j : 0<b := by linarith
      positivity
    positivity
  have g : 0 < a^3+b^3 := by
    rcases ha.eq_or_lt with h|h
    · have j : 0<b := by linarith
      positivity
    positivity
  have h1 : 0 < a*b+b*c+c*a := by
    rcases ha.eq_or_lt with l|l
    · have j : 0<b := by linarith
      have i : 0<c := by linarith
      positivity
    nlinarith [mul_pos l hbc, mul_nonneg hb hc]
  have h2 : 0 < a^2+b*c := by
    rcases ha.eq_or_lt with l|l
    · have j : 0<b := by linarith
      have i : 0<c := by linarith
      positivity
    positivity
  exact ⟨h1,h2,by nlinarith [sq_nonneg a],h,g,by nlinarith [sq_nonneg (a-b)],
    by nlinarith [sq_nonneg (a-b)],by positivity,by positivity⟩

private noncomputable def Gq1_10 (a b c : ℝ) := (a + b)*(2*a^2 + b*c)*(a*c + 2*b^2)*(a + b + c) + (a + c)*(2*a^2 + b*c)*(a*b + 2*c^2)*(a + b + c) - 6*(2*a^2 + b*c)*(a*b + 2*c^2)*(a*c + 2*b^2) + (b + c)*(a*b + 2*c^2)*(a*c + 2*b^2)*(a + b + c)
theorem q1_10 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    6/(a+b+c) ≤ ((b+c)/(2*a^2+b*c) + (c+a)/(2*b^2+c*a) + (a+b)/(2*c^2+a*b)) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have g := cyclicGap Gq1_10 (by intros; unfold Gq1_10; ring) (by intros; unfold Gq1_10; ring_nf; positivity)
    (by intros; unfold Gq1_10; ring_nf; positivity) a b c ha hb hc
  unfold Gq1_10 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gq1_12 (a b c : ℝ) := -3*a^4*b*c*(a^2 + a*c + c^2)*(b^2 + b*c + c^2) + a^2*b*c*(a^2 + a*b + b^2)*(a^2 + a*c + c^2)*(b^2 + b*c + c^2) - 3*a*b^4*c*(a^2 + a*b + b^2)*(a^2 + a*c + c^2) + a*b^2*c*(a^2 + a*b + b^2)*(a^2 + a*c + c^2)*(b^2 + b*c + c^2) - 3*a*b*c^4*(a^2 + a*b + b^2)*(b^2 + b*c + c^2) + a*b*c^2*(a^2 + a*b + b^2)*(a^2 + a*c + c^2)*(b^2 + b*c + c^2) + a*b*(a - b)^2*(a^2 + a*b + b^2)*(a^2 + a*c + c^2)*(b^2 + b*c + c^2) + a*c*(-a + c)^2*(a^2 + a*b + b^2)*(a^2 + a*c + c^2)*(b^2 + b*c + c^2) + b*c*(b - c)^2*(a^2 + a*b + b^2)*(a^2 + a*c + c^2)*(b^2 + b*c + c^2)
theorem q1_12 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (3*a^3/(a^2+a*b+b^2) + 3*b^3/(b^2+b*c+c^2) + 3*c^3/(c^2+c*a+a^2)) ≤ (a+b+c)+((b-c)^2/a + (c-a)^2/b + (a-b)^2/c) := by
  have g := cyclicGap Gq1_12 (by intros; unfold Gq1_12; ring) (by intros; unfold Gq1_12; ring_nf; positivity)
    (by intros; unfold Gq1_12; ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gq1_12 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gq1_13 (a b c : ℝ) := -(a + b)*(a + c)*(a^2 + b*c)*(b + c)*(a*b + c^2)*(a*b + a*c + b*c) - (a + b)*(a + c)*(a^2 + b*c)*(b + c)*(a*c + b^2)*(a*b + a*c + b*c) - (a + b)*(a + c)*(b + c)*(a*b + c^2)*(a*c + b^2)*(a*b + a*c + b*c) + (a^2 + b*c)*(a*b + c^2)*(a*c + b^2)*(a + b + c)*((a + b)*(a + c) + (a + b)*(b + c) + (a + c)*(b + c))
theorem q1_13 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    (1/(a^2+b*c) + 1/(b^2+c*a) + 1/(c^2+a*b)) ≤ (a+b+c)/(a*b+b*c+c*a)*(1/(a+b) + 1/(b+c) + 1/(c+a)) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have g := cyclicGap Gq1_13 (by intros; unfold Gq1_13; ring) (by intros; unfold Gq1_13; ring_nf; positivity)
    (by intros; unfold Gq1_13; ring_nf; positivity) a b c ha hb hc
  unfold Gq1_13 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gq1_14 (a b c : ℝ) := (a + b)^2*(a^2 + b*c)*(a*c + b^2) + (a + c)^2*(a^2 + b*c)*(a*b + c^2) - 6*(a^2 + b*c)*(a*b + c^2)*(a*c + b^2) + (b + c)^2*(a*b + c^2)*(a*c + b^2)
theorem q1_14 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    6 ≤ ((b+c)^2/(a^2+b*c) + (c+a)^2/(b^2+c*a) + (a+b)^2/(c^2+a*b)) := by
  have g := cyclicGap Gq1_14 (by intros; unfold Gq1_14; ring) (by intros; unfold Gq1_14; ring_nf; positivity)
    (by intros; unfold Gq1_14; ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gq1_14 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gq1_15 (a b c : ℝ) := 3*(a + b)^4 + 3*(a + c)^4 + 3*(b + c)^4 + ((a + b)*(a + c) + (a + b)*(b + c) + (a + c)*(b + c))*((a + b)^2 + (a + c)^2 + (b + c)^2) - 2*((a + b)^2 + (a + c)^2 + (b + c)^2)^2
theorem q1_15 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (t1 : a<b+c) (t2 : b<c+a) (t3 : c<a+b) :
    2 ≤ 3*(a^4+b^4+c^4)/(a^2+b^2+c^2)^2+(a*b+b*c+c*a)/(a^2+b^2+c^2) := by
  have g := cyclicGap Gq1_15 (by intros; unfold Gq1_15; ring) (by intros; unfold Gq1_15; ring_nf; positivity)
    (by intros; unfold Gq1_15; ring_nf; positivity) ((b+c-a)/2) ((c+a-b)/2) ((a+b-c)/2) (by linarith) (by linarith) (by linarith)
  unfold Gq1_15 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg g (show 0 ≤ a^2 + b^2 + c^2 by positivity)]

private noncomputable def Gq1_16 (a b c : ℝ) := 3*a^3*(2*a^2 - a*c + 2*c^2)*(2*b^2 - b*c + 2*c^2) - a*(2*a^2 - a*b + 2*b^2)*(2*a^2 - a*c + 2*c^2)*(2*b^2 - b*c + 2*c^2) + 3*b^3*(2*a^2 - a*b + 2*b^2)*(2*a^2 - a*c + 2*c^2) - b*(2*a^2 - a*b + 2*b^2)*(2*a^2 - a*c + 2*c^2)*(2*b^2 - b*c + 2*c^2) + 3*c^3*(2*a^2 - a*b + 2*b^2)*(2*b^2 - b*c + 2*c^2) - c*(2*a^2 - a*b + 2*b^2)*(2*a^2 - a*c + 2*c^2)*(2*b^2 - b*c + 2*c^2)
theorem q1_16 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    (a+b+c)/3 ≤ (a^3/(2*a^2-a*b+2*b^2) + b^3/(2*b^2-b*c+2*c^2) + c^3/(2*c^2-c*a+2*a^2)) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have g := cyclicGap Gq1_16 (by intros; unfold Gq1_16; ring) (by intros; unfold Gq1_16; ring_nf; positivity)
    (by intros; unfold Gq1_16; ring_nf; positivity) a b c ha hb hc
  unfold Gq1_16 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gq1_17 (a b c : ℝ) := -18*(a + b)*(a + c)*(b + c)*(a + b + c)^2 + 45*(a + b)*(a + c)*(b + c)*(a*b + a*c + b*c) + 8*(a + b + c)^2*(a^3 + b^3 + c^3)
theorem q1_17 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    3/8+15/8 ≤ (a^3+b^3+c^3)/((a+b)*(b+c)*(c+a))+45*(a*b+b*c+c*a)/(8*(a+b+c)^2) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have g := cyclicGap Gq1_17 (by intros; unfold Gq1_17; ring) (by intros; unfold Gq1_17; ring_nf; positivity)
    (by intros; unfold Gq1_17; ring_nf; positivity) a b c ha hb hc
  unfold Gq1_17 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gq1_18 (a b c : ℝ) := 2*a^4*(a^3 + c^3)*(b^3 + c^3) - a*(a^3 + b^3)*(a^3 + c^3)*(b^3 + c^3) + 2*b^4*(a^3 + b^3)*(a^3 + c^3) - b*(a^3 + b^3)*(a^3 + c^3)*(b^3 + c^3) + 2*c^4*(a^3 + b^3)*(b^3 + c^3) - c*(a^3 + b^3)*(a^3 + c^3)*(b^3 + c^3)
theorem q1_18 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    (a+b+c)/2 ≤ (a^4/(a^3+b^3) + b^4/(b^3+c^3) + c^4/(c^3+a^3)) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have g := cyclicGap Gq1_18 (by intros; unfold Gq1_18; ring) (by intros; unfold Gq1_18; ring_nf; positivity)
    (by intros; unfold Gq1_18; ring_nf; positivity) a b c ha hb hc
  unfold Gq1_18 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gq1_19 (a b c : ℝ) := -4*a*b*c*(a^2 + b^2 + c^2) - 5*a*b*c*(a*b + a*c + b*c) + (a + b + c)*(a*b + a*c + b*c)^2
theorem q1_19 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    5+4*(a^2+b^2+c^2)/(a*b+b*c+c*a) ≤ (a+b+c)*(1/a + 1/b + 1/c) := by
  have g := cyclicGap Gq1_19 (by intros; unfold Gq1_19; ring) (by intros; unfold Gq1_19; ring_nf; positivity)
    (by intros; unfold Gq1_19; ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gq1_19 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gq1_22 (a b c : ℝ) := -4*a^4*b^2*c^2 - 4*a^2*b^4*c^2 - 4*a^2*b^2*c^4 + a^2*b^2*(a*c + b^2)^2 + a^2*c^2*(a^2 + b*c)^2 + b^2*c^2*(a*b + c^2)^2
theorem q1_22base (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    4*(a^2+b^2+c^2) ≤ ((a+b^2/c)^2 + (b+c^2/a)^2 + (c+a^2/b)^2) := by
  have g := cyclicGap Gq1_22 (by intros; unfold Gq1_22; ring) (by intros; unfold Gq1_22; ring_nf; positivity)
    (by intros; unfold Gq1_22; ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gq1_22 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

-- Continuation
theorem q1_22 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hs : 3≤a+b+c) :
    12*(a^2+b^2+c^2)/(a+b+c) ≤ (a+b^2/c)^2 + (b+c^2/a)^2 + (c+a^2/b)^2 := by
  apply le_trans _ (q1_22base a b c ha hb hc)
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg (show 0 ≤ a^2+b^2+c^2 by positivity) (sub_nonneg.mpr hs)]
end V1

#print axioms V1.q1_10
#print axioms V1.q1_12
#print axioms V1.q1_13
#print axioms V1.q1_14
#print axioms V1.q1_15
#print axioms V1.q1_16
#print axioms V1.q1_17
#print axioms V1.q1_18
#print axioms V1.q1_19
#print axioms V1.q1_22base
#print axioms V1.q1_22
