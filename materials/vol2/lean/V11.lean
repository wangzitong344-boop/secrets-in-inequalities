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

private noncomputable def Gex112 (a b c : ℝ) := a^3 - 3*a*b*c + b^3 + c^3
theorem ex112 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    3*(a*b*c) ≤ (a^3+b^3+c^3) := by
  have g := cyclicGap Gex112 (by intros; unfold Gex112; ring) (by intros; unfold Gex112; ring_nf; positivity)
    (by intros; unfold Gex112; ring_nf; positivity) a b c ha hb hc
  unfold Gex112 at g
  linarith only [g]

private noncomputable def Gex113 (a b c : ℝ) := -8*a*b*c + (a + b)*(a + c)*(b + c)
theorem ex113 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    8*(a*b*c) ≤ ((a+b)*(b+c)*(c+a)) := by
  have g := cyclicGap Gex113 (by intros; unfold Gex113; ring) (by intros; unfold Gex113; ring_nf; positivity)
    (by intros; unfold Gex113; ring_nf; positivity) a b c ha hb hc
  unfold Gex113 at g
  linarith only [g]

private noncomputable def Gex114 (a b c : ℝ) := a^3 + 3*a*b*c - a*b*(a + b) - a*c*(a + c) + b^3 - b*c*(b + c) + c^3
theorem ex114 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    (a*b*(a+b) + b*c*(b+c) + c*a*(c+a)) ≤ (a^3+b^3+c^3)+3*(a*b*c) := by
  have g := cyclicGap Gex114 (by intros; unfold Gex114; ring) (by intros; unfold Gex114; ring_nf; positivity)
    (by intros; unfold Gex114; ring_nf; positivity) a b c ha hb hc
  unfold Gex114 at g
  linarith only [g]

private noncomputable def Gex115 (a b c : ℝ) := 8*a*b*c*(a*b + a*c + b*c) + (a + b)*(a + c)*(b + c)*(a^2 + b^2 + c^2) - 2*(a + b)*(a + c)*(b + c)*(a*b + a*c + b*c)
theorem ex115 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    2 ≤ (a^2+b^2+c^2)/(a*b+b*c+c*a)+8*(a*b*c)/((a+b)*(b+c)*(c+a)) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have g := cyclicGap Gex115 (by intros; unfold Gex115; ring) (by intros; unfold Gex115; ring_nf; positivity)
    (by intros; unfold Gex115; ring_nf; positivity) a b c ha hb hc
  unfold Gex115 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex116 (a b c : ℝ) := 3*(a + b)*(a + c)*(b + c)*(a^2 + b^2 + c^2) - (a + b)*(a + c)*(b^2 + c^2)*(a + b + c) - (a + b)*(a^2 + c^2)*(b + c)*(a + b + c) - (a + c)*(a^2 + b^2)*(b + c)*(a + b + c)
theorem ex116 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    ((a^2+b^2)/(a+b) + (b^2+c^2)/(b+c) + (c^2+a^2)/(c+a)) ≤ 3*(a^2+b^2+c^2)/(a+b+c) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have g := cyclicGap Gex116 (by intros; unfold Gex116; ring) (by intros; unfold Gex116; ring_nf; positivity)
    (by intros; unfold Gex116; ring_nf; positivity) a b c ha hb hc
  unfold Gex116 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex117aux (a b c : ℝ) := a*(2*b^2 + (a + c)^2)*(2*c^2 + (a + b)^2)*(2*a - b - c) + b*(2*a^2 + (b + c)^2)*(2*c^2 + (a + b)^2)*(-a + 2*b - c) + c*(2*a^2 + (b + c)^2)*(2*b^2 + (a + c)^2)*(-a - b + 2*c)
theorem ex117auxbase (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    0 ≤ ((2*a^2-a*(b+c))/(2*a^2+(b+c)^2) + (2*b^2-b*(c+a))/(2*b^2+(c+a)^2) + (2*c^2-c*(a+b))/(2*c^2+(a+b)^2)) := by
  have g := cyclicGap Gex117aux (by intros; unfold Gex117aux; ring) (by intros; unfold Gex117aux; ring_nf; positivity)
    (by intros; unfold Gex117aux; ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gex117aux at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex118 (a b c : ℝ) := -9*(a + b)^2*(a + c)^2*(b + c)^2 + 4*(a + b)^2*(a + c)^2*(a*b + a*c + b*c) + 4*(a + b)^2*(b + c)^2*(a*b + a*c + b*c) + 4*(a + c)^2*(b + c)^2*(a*b + a*c + b*c)
theorem ex118 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    9/(4*(a*b+b*c+c*a)) ≤ (1/(a+b)^2 + 1/(b+c)^2 + 1/(c+a)^2) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have g := cyclicGap Gex118 (by intros; unfold Gex118; ring) (by intros; unfold Gex118; ring_nf; positivity)
    (by intros; unfold Gex118; ring_nf; positivity) a b c ha hb hc
  unfold Gex118 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex131 (a b c : ℝ) := (2*a^2 - b*c)*(a^2 - a*b + b^2)*(a^2 - a*c + c^2) + (-a*b + 2*c^2)*(a^2 - a*c + c^2)*(b^2 - b*c + c^2) + (-a*c + 2*b^2)*(a^2 - a*b + b^2)*(b^2 - b*c + c^2) - 3*(a^2 - a*b + b^2)*(a^2 - a*c + c^2)*(b^2 - b*c + c^2)
theorem ex131 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    3 ≤ ((2*a^2-b*c)/(b^2-b*c+c^2) + (2*b^2-c*a)/(c^2-c*a+a^2) + (2*c^2-a*b)/(a^2-a*b+b^2)) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have g := cyclicGap Gex131 (by intros; unfold Gex131; ring) (by intros; unfold Gex131; ring_nf; positivity)
    (by intros; unfold Gex131; ring_nf; positivity) a b c ha hb hc
  unfold Gex131 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex132 (a b c : ℝ) := (a^2 + b*c)*(a*b + c^2)*(a - 2*b + c) + (a^2 + b*c)*(a*c + b^2)*(a + b - 2*c) + (a*b + c^2)*(a*c + b^2)*(-2*a + b + c)
theorem ex132 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    0 ≤ ((b+c-2*a)/(a^2+b*c) + (c+a-2*b)/(b^2+c*a) + (a+b-2*c)/(c^2+a*b)) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have g := cyclicGap Gex132 (by intros; unfold Gex132; ring) (by intros; unfold Gex132; ring_nf; positivity)
    (by intros; unfold Gex132; ring_nf; positivity) a b c ha hb hc
  unfold Gex132 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

-- Continuation
private theorem reduce117 (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) (h : 1≤x*y*z) :
    (2*(x^2)^2-x^2*(y^2+z^2))/(2*(x^2)^2+(y^2+z^2)^2) ≤
    (x^5-x^2)/(x^5+y^2+z^2) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have t : 0 ≤ x*(y^2+z^2)-2 := by nlinarith [mul_nonneg hx.le (sq_nonneg (y-z))]
  linarith only [mul_nonneg (show 0 ≤ x^4*(x^2+y^2+z^2) by positivity) t]
theorem ex117 (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) (h : 1≤x*y*z) :
    0 ≤ (x^5-x^2)/(x^5+y^2+z^2)+(y^5-y^2)/(y^5+z^2+x^2)+(z^5-z^2)/(z^5+x^2+y^2) := by
  exact le_trans (ex117auxbase (x^2) (y^2) (z^2) (by positivity) (by positivity) (by positivity))
    (add_le_add (add_le_add (reduce117 x y z hx hy hz h)
      (reduce117 y z x hy hz hx (by linarith))) (reduce117 z x y hz hx hy (by linarith)))
end V1

#print axioms V1.ex112
#print axioms V1.ex113
#print axioms V1.ex114
#print axioms V1.ex115
#print axioms V1.ex116
#print axioms V1.ex117auxbase
#print axioms V1.ex118
#print axioms V1.ex131
#print axioms V1.ex132
#print axioms V1.ex117
