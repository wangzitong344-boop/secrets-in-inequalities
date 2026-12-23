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

private noncomputable def Gex135 (a b c : ℝ) := 4*a*b*(a + c)^2*(b + c)^2*(a + b + c)^2 + 4*a*c*(a + b)^2*(b + c)^2*(a + b + c)^2 + 4*b*c*(a + b)^2*(a + c)^2*(a + b + c)^2 - 7*(a + b)^2*(a + c)^2*(b + c)^2*(a + b + c)^2 + 12*(a + b)^2*(a + c)^2*(b + c)^2*(a^2 + b^2 + c^2)
theorem ex135 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    7/4 ≤ (a*b/(a+b)^2 + b*c/(b+c)^2 + c*a/(c+a)^2)+3*(a^2+b^2+c^2)/(a+b+c)^2 := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have g := cyclicGap Gex135 (by intros; unfold Gex135; ring) (by intros; unfold Gex135; ring_nf; positivity)
    (by intros; unfold Gex135; ring_nf; positivity) a b c ha hb hc
  unfold Gex135 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex137 (a b c : ℝ) := 2*(a^2 + b^2)*(a^2 + c^2)*(2*a^2 + b*c) - 9*(a^2 + b^2)*(a^2 + c^2)*(b^2 + c^2) + 2*(a^2 + b^2)*(b^2 + c^2)*(a*c + 2*b^2) + 2*(a^2 + c^2)*(b^2 + c^2)*(a*b + 2*c^2)
theorem ex137 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    9/2 ≤ ((2*a^2+b*c)/(b^2+c^2) + (2*b^2+c*a)/(c^2+a^2) + (2*c^2+a*b)/(a^2+b^2)) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have g := cyclicGap Gex137 (by intros; unfold Gex137; ring) (by intros; unfold Gex137; ring_nf; positivity)
    (by intros; unfold Gex137; ring_nf; positivity) a b c ha hb hc
  unfold Gex137 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex137note (a b c : ℝ) := 4*(a + b)^2*(a + c)^2*(2*a^2 + 5*b*c) - 21*(a + b)^2*(a + c)^2*(b + c)^2 + 4*(a + b)^2*(b + c)^2*(5*a*c + 2*b^2) + 4*(a + c)^2*(b + c)^2*(5*a*b + 2*c^2)
theorem ex137note (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    21/4 ≤ ((2*a^2+5*b*c)/(b+c)^2 + (2*b^2+5*c*a)/(c+a)^2 + (2*c^2+5*a*b)/(a+b)^2) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have g := cyclicGap Gex137note (by intros; unfold Gex137note; ring) (by intros; unfold Gex137note; ring_nf; positivity)
    (by intros; unfold Gex137note; ring_nf; positivity) a b c ha hb hc
  unfold Gex137note at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex1311 (a b c : ℝ) := 2*a*(a + b)*(a + c)*(a + b + c)^2 + 2*b*(a + b)*(b + c)*(a + b + c)^2 + 2*c*(a + c)*(b + c)*(a + b + c)^2 - 7*(a + b)*(a + c)*(b + c)*(a + b + c)^2 + 12*(a + b)*(a + c)*(b + c)*(a*b + a*c + b*c)
theorem ex1311 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    7/2 ≤ (a/(b+c) + b/(c+a) + c/(a+b))+6*(a*b+b*c+c*a)/(a+b+c)^2 := by
  have g := cyclicGap Gex1311 (by intros; unfold Gex1311; ring) (by intros; unfold Gex1311; ring_nf; positivity)
    (by intros; unfold Gex1311; ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gex1311 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex141 (a b c : ℝ) := a^2*c + a*b^2 - 3*a*b*c + b*c^2
theorem ex141 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    3 ≤ (a/b + b/c + c/a) := by
  have g := cyclicGap Gex141 (by intros; unfold Gex141; ring) (by intros; unfold Gex141; ring_nf; positivity)
    (by intros; unfold Gex141; ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gex141 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex142 (a b c : ℝ) := a^3*c*(a^2 + b^2 + c^2) + a*b^3*(a^2 + b^2 + c^2) - 3*a*b*c*(a^3 + b^3 + c^3) + b*c^3*(a^2 + b^2 + c^2)
theorem ex142 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    3*(a^3+b^3+c^3)/(a^2+b^2+c^2) ≤ (a^2/b + b^2/c + c^2/a) := by
  have g := cyclicGap Gex142 (by intros; unfold Gex142; ring) (by intros; unfold Gex142; ring_nf; positivity)
    (by intros; unfold Gex142; ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gex142 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex144 (a b c : ℝ) := -2*(a + b)^2*(a + c)*(b + c)*(a + 2*b + c)*(2*a + b + c) + (a + b)^2*(a + c)*(a + b + 2*c)*(a + 2*b + c)*(2*a + b + c) - 2*(a + b)*(a + c)^2*(b + c)*(a + b + 2*c)*(2*a + b + c) - 2*(a + b)*(a + c)*(b + c)^2*(a + b + 2*c)*(a + 2*b + c) + (a + b)*(b + c)^2*(a + b + 2*c)*(a + 2*b + c)*(2*a + b + c) + (a + c)^2*(b + c)*(a + b + 2*c)*(a + 2*b + c)*(2*a + b + c)
theorem ex144 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (t1 : a<b+c) (t2 : b<c+a) (t3 : c<a+b) :
    (2*a/(b+c) + 2*b/(c+a) + 2*c/(a+b)) ≤ (a/b + b/c + c/a) := by
  have g := cyclicGap Gex144 (by intros; unfold Gex144; ring) (by intros; unfold Gex144; ring_nf; positivity)
    (by intros; unfold Gex144; ring_nf; positivity) ((b+c-a)/2) ((c+a-b)/2) ((a+b-c)/2) (by linarith) (by linarith) (by linarith)
  unfold Gex144 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex147hom (a b c : ℝ) := -3*a*(a + b)*(a + c)*(b + c) - 3*b*(a + b)*(a + c)*(b + c) - 3*c*(a + b)*(a + c)*(b + c) + (a + b)*(a + c)*(3*b^2 + c*(a + b + c)) + (a + b)*(b + c)*(a*(a + b + c) + 3*c^2) + (a + c)*(3*a^2 + b*(a + b + c))*(b + c)
theorem ex147hom (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    (a+b+c) ≤ ((a^2+b*(a+b+c)/3)/(a+b) + (b^2+c*(a+b+c)/3)/(b+c) + (c^2+a*(a+b+c)/3)/(c+a)) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have g := cyclicGap Gex147hom (by intros; unfold Gex147hom; ring) (by intros; unfold Gex147hom; ring_nf; positivity)
    (by intros; unfold Gex147hom; ring_nf; positivity) a b c ha hb hc
  unfold Gex147hom at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex147note (a b c : ℝ) := 3*(a + b)*(a + b + 4*c)*(4*a + b + c) + 3*(a + c)*(a + b + 4*c)*(a + 4*b + c) + 3*(b + c)*(a + 4*b + c)*(4*a + b + c) - 3*(a + b + 4*c)*(a + 4*b + c)*(4*a + b + c)
theorem ex147notebase (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hs : 0<a+b+c) :
    3 ≤ (3*(a+b)/(3*b+(a+b+c)) + 3*(b+c)/(3*c+(a+b+c)) + 3*(c+a)/(3*a+(a+b+c))) := by
  have hn : 0<a ∨ 0<b ∨ 0<c := by by_contra! h; linarith
  have h2 : 0<a^2+b^2+c^2 := by rcases hn with h|h|h <;> positivity
  have h3 : 0<a^3+b^3+c^3 := by rcases hn with h|h|h <;> positivity
  have h4 : 0<a^4+b^4+c^4 := by rcases hn with h|h|h <;> positivity
  have g := cyclicGap Gex147note (by intros; unfold Gex147note; ring) (by intros; unfold Gex147note; ring_nf; positivity)
    (by intros; unfold Gex147note; ring_nf; positivity) a b c ha hb hc
  unfold Gex147note at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex1410 (a b c : ℝ) := 3*a^3*(a^2 + 2*c^2)*(2*b^2 + c^2) - a*(a^2 + 2*c^2)*(2*a^2 + b^2)*(2*b^2 + c^2) + 3*b^3*(a^2 + 2*c^2)*(2*a^2 + b^2) - b*(a^2 + 2*c^2)*(2*a^2 + b^2)*(2*b^2 + c^2) + 3*c^3*(2*a^2 + b^2)*(2*b^2 + c^2) - c*(a^2 + 2*c^2)*(2*a^2 + b^2)*(2*b^2 + c^2)
theorem ex1410 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (a+b+c)/3 ≤ (a^3/(2*a^2+b^2) + b^3/(2*b^2+c^2) + c^3/(2*c^2+a^2)) := by
  have g := cyclicGap Gex1410 (by intros; unfold Gex1410; ring) (by intros; unfold Gex1410; ring_nf; positivity)
    (by intros; unfold Gex1410; ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gex1410 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

end V1

#print axioms V1.ex135
#print axioms V1.ex137
#print axioms V1.ex137note
#print axioms V1.ex1311
#print axioms V1.ex141
#print axioms V1.ex142
#print axioms V1.ex144
#print axioms V1.ex147hom
#print axioms V1.ex147notebase
#print axioms V1.ex1410
