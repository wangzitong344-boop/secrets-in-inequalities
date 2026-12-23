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

private noncomputable def Gq1_1 (a b c : ℝ) := 3*a*b*c*(a + b)*(a + c)*(b + c) + 6*a*(a + b)*(a + c)*(a^3 + b^3 + c^3) + 6*b*(a + b)*(b + c)*(a^3 + b^3 + c^3) + 6*c*(a + c)*(b + c)*(a^3 + b^3 + c^3) - 10*(a + b)*(a + c)*(b + c)*(a^3 + b^3 + c^3)
theorem q1_1 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    5/3 ≤ (a/(b+c) + b/(c+a) + c/(a+b))+(a*b*c)/(2*(a^3+b^3+c^3)) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have g := cyclicGap Gq1_1 (by intros; unfold Gq1_1; ring) (by intros; unfold Gq1_1; ring_nf; positivity)
    (by intros; unfold Gq1_1; ring_nf; positivity) a b c ha hb hc
  unfold Gq1_1 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gq1_2 (a b c : ℝ) := 54*a^2*b^2*c^2 - 5*a*b*c*(a + b + c)^3 + (a + b + c)^3*(a^3 + b^3 + c^3)
theorem q1_2 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    5 ≤ (a^3+b^3+c^3)/(a*b*c)+54*(a*b*c)/(a+b+c)^3 := by
  have g := cyclicGap Gq1_2 (by intros; unfold Gq1_2; ring) (by intros; unfold Gq1_2; ring_nf; positivity)
    (by intros; unfold Gq1_2; ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gq1_2 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gq1_3 (a b c : ℝ) := 8*a*b*c*(a + b + c)^2 - 3*(a + b)*(a + c)*(b + c)*(a + b + c)^2 + 6*(a + b)*(a + c)*(b + c)*(a^2 + b^2 + c^2)
theorem q1_3 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    3 ≤ 8*(a*b*c)/((a+b)*(b+c)*(c+a))+6*(a^2+b^2+c^2)/(a+b+c)^2 := by
  have g := cyclicGap Gq1_3 (by intros; unfold Gq1_3; ring) (by intros; unfold Gq1_3; ring_nf; positivity)
    (by intros; unfold Gq1_3; ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gq1_3 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gq1_4 (a b c : ℝ) := a*b*c*(a + b + c)^2*(a^2 + b^2 + c^2) - 5*(a + b + c)*(a^2 + b^2 + c^2)*(a^4 + b^4 + c^4) + 12*(a^3 + b^3 + c^3)*(a^4 + b^4 + c^4)
theorem q1_4 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hs : 0<a+b+c) :
    5 ≤ (a*b*c)*(a+b+c)/(a^4+b^4+c^4)+12*(a^3+b^3+c^3)/((a+b+c)*(a^2+b^2+c^2)) := by
  have hn : 0<a ∨ 0<b ∨ 0<c := by by_contra! h; linarith
  have h2 : 0<a^2+b^2+c^2 := by rcases hn with h|h|h <;> positivity
  have h3 : 0<a^3+b^3+c^3 := by rcases hn with h|h|h <;> positivity
  have h4 : 0<a^4+b^4+c^4 := by rcases hn with h|h|h <;> positivity
  have g := cyclicGap Gq1_4 (by intros; unfold Gq1_4; ring) (by intros; unfold Gq1_4; ring_nf; positivity)
    (by intros; unfold Gq1_4; ring_nf; positivity) a b c ha hb hc
  unfold Gq1_4 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gq1_5 (a b c : ℝ) := -2*a^2*(a + b + c)*(a*b + a*c + b*c) + 9*a*b*c*(a*b + a*c + b*c) - 2*b^2*(a + b + c)*(a*b + a*c + b*c) - 2*c^2*(a + b + c)*(a*b + a*c + b*c) + 3*(a + b + c)*(a^4 + b^4 + c^4)
theorem q1_5 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    2*(a^2+b^2+c^2)/3 ≤ (a^4+b^4+c^4)/(a*b+b*c+c*a)+3*(a*b*c)/(a+b+c) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have g := cyclicGap Gq1_5 (by intros; unfold Gq1_5; ring) (by intros; unfold Gq1_5; ring_nf; positivity)
    (by intros; unfold Gq1_5; ring_nf; positivity) a b c ha hb hc
  unfold Gq1_5 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gq1_6 (a b c : ℝ) := -11*a*(a^2 + b^2 + c^2)*(a^3 + b^3 + c^3) - 11*b*(a^2 + b^2 + c^2)*(a^3 + b^3 + c^3) - 11*c*(a^2 + b^2 + c^2)*(a^3 + b^3 + c^3) + 12*(a^2 + b^2 + c^2)*(a^2*b^2 + a^2*c^2 + b^2*c^2) + 21*(a^3 + b^3 + c^3)^2
theorem q1_6 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hs : 0<a+b+c) :
    11*(a+b+c) ≤ 21*(a^3+b^3+c^3)/(a^2+b^2+c^2)+12*(a^2*b^2 + b^2*c^2 + c^2*a^2)/(a^3+b^3+c^3) := by
  have hn : 0<a ∨ 0<b ∨ 0<c := by by_contra! h; linarith
  have h2 : 0<a^2+b^2+c^2 := by rcases hn with h|h|h <;> positivity
  have h3 : 0<a^3+b^3+c^3 := by rcases hn with h|h|h <;> positivity
  have h4 : 0<a^4+b^4+c^4 := by rcases hn with h|h|h <;> positivity
  have g := cyclicGap Gq1_6 (by intros; unfold Gq1_6; ring) (by intros; unfold Gq1_6; ring_nf; positivity)
    (by intros; unfold Gq1_6; ring_nf; positivity) a b c ha hb hc
  unfold Gq1_6 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gq1_7 (a b c : ℝ) := -6*(a + b)^2*(a + c)*(b + c)*(a + 2*b + c)*(2*a + b + c) - 6*(a + b)*(a + c)^2*(b + c)*(a + b + 2*c)*(2*a + b + c) - 6*(a + b)*(a + c)*(b + c)^2*(a + b + 2*c)*(a + 2*b + c) + (a + b + 2*c)*(a + 2*b + c)*(2*a + b + c)*(2*a + 2*b + 2*c)*((a + b)*(a + c) + (a + b)*(b + c) + (a + c)*(b + c))
theorem q1_7 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (t1 : a<b+c) (t2 : b<c+a) (t3 : c<a+b) :
    6*(a/(b+c) + b/(c+a) + c/(a+b)) ≤ (a+b+c)*(1/a + 1/b + 1/c) := by
  have g := cyclicGap Gq1_7 (by intros; unfold Gq1_7; ring) (by intros; unfold Gq1_7; ring_nf; positivity)
    (by intros; unfold Gq1_7; ring_nf; positivity) ((b+c-a)/2) ((c+a-b)/2) ((a+b-c)/2) (by linarith) (by linarith) (by linarith)
  unfold Gq1_7 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gq1_8 (a b c : ℝ) := -27*a^8*b^4*c^4 - 27*a^4*b^8*c^4 - 27*a^4*b^4*c^8 + (a^3*c + a*b^3 + b*c^3)^4
theorem q1_8base (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    27*(a^4+b^4+c^4) ≤ (a^2/b + b^2/c + c^2/a)^4 := by
  have g := cyclicGap Gq1_8 (by intros; unfold Gq1_8; ring) (by intros; unfold Gq1_8; ring_nf; positivity)
    (by intros; unfold Gq1_8; ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gq1_8 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

end V1

#print axioms V1.q1_1
#print axioms V1.q1_2
#print axioms V1.q1_3
#print axioms V1.q1_4
#print axioms V1.q1_5
#print axioms V1.q1_6
#print axioms V1.q1_7
#print axioms V1.q1_8base
