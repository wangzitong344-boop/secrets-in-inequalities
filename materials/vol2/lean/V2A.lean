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
namespace V2A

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

private noncomputable def Gex211 (a b c : ℝ) := -27*a*b*c + (a + b + c)^3
theorem ex211 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    27*(a*b*c) ≤ (a+b+c)^3 := by
  have g := cyclicGap Gex211 (by intros; unfold Gex211; ring) (by intros; unfold Gex211; ring_nf; positivity)
    (by intros; unfold Gex211; ring_nf; positivity) a b c ha hb hc
  unfold Gex211 at g
  linarith only [g]

private noncomputable def Gex212 (a b c : ℝ) := 27*a*b*c - 4*(a + b + c)^3 + 9*(a + b + c)*(a^2 + b^2 + c^2)
theorem ex212 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    4*(a+b+c)^3 ≤ 9*(a+b+c)*(a^2+b^2+c^2)+27*(a*b*c) := by
  have g := cyclicGap Gex212 (by intros; unfold Gex212; ring) (by intros; unfold Gex212; ring_nf; positivity)
    (by intros; unfold Gex212; ring_nf; positivity) a b c ha hb hc
  unfold Gex212 at g
  linarith only [g]

private noncomputable def Gex216 (a b c : ℝ) := -4*a*b*(a + b) - 4*a*c*(a + c) - 4*b*c*(b + c) + (a + b + c)^3
theorem ex216 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    4*(a*b*(a+b) + b*c*(b+c) + c*a*(c+a)) ≤ (a+b+c)^3 := by
  have g := cyclicGap Gex216 (by intros; unfold Gex216; ring) (by intros; unfold Gex216; ring_nf; positivity)
    (by intros; unfold Gex216; ring_nf; positivity) a b c ha hb hc
  unfold Gex216 at g
  linarith only [g]

private noncomputable def Gex217 (a b c : ℝ) := a^2*(a^2 - a*b + b^2)*(a^2 - a*c + c^2) + b^2*(a^2 - a*b + b^2)*(b^2 - b*c + c^2) + c^2*(a^2 - a*c + c^2)*(b^2 - b*c + c^2) - 2*(a^2 - a*b + b^2)*(a^2 - a*c + c^2)*(b^2 - b*c + c^2)
theorem ex217 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    2 ≤ (a^2/(b^2-b*c+c^2) + b^2/(c^2-c*a+a^2) + c^2/(a^2-a*b+b^2)) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have g := cyclicGap Gex217 (by intros; unfold Gex217; ring) (by intros; unfold Gex217; ring_nf; positivity)
    (by intros; unfold Gex217; ring_nf; positivity) a b c ha hb hc
  unfold Gex217 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex221 (a b c : ℝ) := -25*(a + b)^2*(a + c)^2*(b + c)^2 + 4*(a*b + a*c + b*c)*(a^2 + 3*a*b + 3*a*c + b^2 + 3*b*c + c^2)^2
theorem ex221 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    25*((a+b)*(b+c)*(c+a))^2 ≤ 4*(a*b+b*c+c*a)*((a^2+b^2+c^2)+3*(a*b+b*c+c*a))^2 := by
  have g := cyclicGap Gex221 (by intros; unfold Gex221; ring) (by intros; unfold Gex221; ring_nf; positivity)
    (by intros; unfold Gex221; ring_nf; positivity) a b c ha hb hc
  unfold Gex221 at g
  linarith only [g]

private noncomputable def Gex222 (a b c : ℝ) := 3*(a + b + c)^6 - 64*(a^2 + a*b + b^2)*(a^2 + a*c + c^2)*(b^2 + b*c + c^2)
theorem ex222 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    64*(a^2+a*b+b^2)*(b^2+b*c+c^2)*(c^2+c*a+a^2) ≤ 3*(a+b+c)^6 := by
  have g := cyclicGap Gex222 (by intros; unfold Gex222; ring) (by intros; unfold Gex222; ring_nf; positivity)
    (by intros; unfold Gex222; ring_nf; positivity) a b c ha hb hc
  unfold Gex222 at g
  linarith only [g]

private noncomputable def Gex228 (a b c : ℝ) := (a + b + c)^4*(a*b + a*c + b*c) - 8*(a^2 + b^2 + c^2)*(a^2*b^2 + a^2*c^2 + b^2*c^2)
theorem ex228 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    8*(a^2+b^2+c^2)*(a^2*b^2+b^2*c^2+c^2*a^2) ≤ (a*b+b*c+c*a)*(a+b+c)^4 := by
  have g := cyclicGap Gex228 (by intros; unfold Gex228; ring) (by intros; unfold Gex228; ring_nf; positivity)
    (by intros; unfold Gex228; ring_nf; positivity) a b c ha hb hc
  unfold Gex228 at g
  linarith only [g]

private noncomputable def Gex252 (a b c : ℝ) := a^3 + 3*a*b*c - a*b*(a + b) - a*c*(a + c) + b^3 - b*c*(b + c) + c^3
theorem ex252 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    (a*b*(a+b) + b*c*(b+c) + c*a*(c+a)) ≤ (a^3+b^3+c^3)+3*(a*b*c) := by
  have g := cyclicGap Gex252 (by intros; unfold Gex252; ring) (by intros; unfold Gex252; ring_nf; positivity)
    (by intros; unfold Gex252; ring_nf; positivity) a b c ha hb hc
  unfold Gex252 at g
  linarith only [g]

private noncomputable def Gexq1 (a b c : ℝ) := 108*(a + b)*(a + c)*(b + c) - 13*(2*a + 2*b + 2*c)^3 + 27*(2*a + 2*b + 2*c)*((a + b)^2 + (a + c)^2 + (b + c)^2)
theorem exq1 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (t1 : a<b+c) (t2 : b<c+a) (t3 : c<a+b) :
    13*(a+b+c)^3 ≤ 27*(a+b+c)*(a^2+b^2+c^2)+108*(a*b*c) := by
  have g := cyclicGap Gexq1 (by intros; unfold Gexq1; ring) (by intros; unfold Gexq1; ring_nf; positivity)
    (by intros; unfold Gexq1; ring_nf; positivity) ((b+c-a)/2) ((c+a-b)/2) ((a+b-c)/2) (by linarith) (by linarith) (by linarith)
  unfold Gexq1 at g
  linarith only [g]

private noncomputable def Gexq3 (a b c : ℝ) := -54*a^2*b^2 - 54*a^2*c^2 - 54*b^2*c^2 - (a + b + c)^4 + 9*(a + b + c)^2*(a^2 + b^2 + c^2)
theorem exq3 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    (a+b+c)^4+54*(a^2*b^2 + b^2*c^2 + c^2*a^2) ≤ 9*(a+b+c)^2*(a^2+b^2+c^2) := by
  have g := cyclicGap Gexq3 (by intros; unfold Gexq3; ring) (by intros; unfold Gexq3; ring_nf; positivity)
    (by intros; unfold Gexq3; ring_nf; positivity) a b c ha hb hc
  unfold Gexq3 at g
  linarith only [g]

private noncomputable def Gexq16 (a b c : ℝ) := 8*a*b*c*(a*b + a*c + b*c) + (a + b)*(a + c)*(b + c)*(a^2 + b^2 + c^2) - 2*(a + b)*(a + c)*(b + c)*(a*b + a*c + b*c)
theorem exq16 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    2 ≤ (a^2+b^2+c^2)/(a*b+b*c+c*a)+8*(a*b*c)/((a+b)*(b+c)*(c+a)) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have g := cyclicGap Gexq16 (by intros; unfold Gexq16; ring) (by intros; unfold Gexq16; ring_nf; positivity)
    (by intros; unfold Gexq16; ring_nf; positivity) a b c ha hb hc
  unfold Gexq16 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

end V2A

#print axioms V2A.ex211
#print axioms V2A.ex212
#print axioms V2A.ex216
#print axioms V2A.ex217
#print axioms V2A.ex221
#print axioms V2A.ex222
#print axioms V2A.ex228
#print axioms V2A.ex252
#print axioms V2A.exq1
#print axioms V2A.exq3
#print axioms V2A.exq16
