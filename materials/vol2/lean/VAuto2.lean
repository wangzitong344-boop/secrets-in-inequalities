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
namespace VAuto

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

private noncomputable def Gex784 (a b c : ℝ) := 8*a*b*c*(a + b + c)^2 - 3*(a + b)*(a + c)*(b + c)*(a + b + c)^2 + 6*(a + b)*(a + c)*(b + c)*(a^2 + b^2 + c^2)
theorem ex784 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    3 ≤ 6*(a^2+b^2+c^2)/(a+b+c)^2+8*(a*b*c)/((a+b)*(b+c)*(c+a)) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have pair : (0<a ∧ 0<b) ∨ (0<b ∧ 0<c) ∨ (0<c ∧ 0<a) := by
    rcases ha.eq_or_lt with h|h
    · exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
    rcases hb.eq_or_lt with l|l
    · exact Or.inr (Or.inr ⟨by linarith,h⟩)
    exact Or.inl ⟨h,l⟩
  have hs : 0<a+b+c := by linarith
  have hx : 0<a^2*b+b^2*c+c^2*a := by rcases pair with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> positivity
  have hy : 0<a*b^2+b*c^2+c*a^2 := by rcases pair with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> positivity
  have hz : 0<a^2*b^2+b^2*c^2+c^2*a^2 := by rcases pair with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> positivity
  have g := cyclicGap Gex784 (by intros; unfold Gex784; ring) (by intros; unfold Gex784; ring_nf; positivity)
    (by intros; unfold Gex784; ring_nf; positivity) a b c ha hb hc
  unfold Gex784 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex786note (a b c : ℝ) := -(a^2*b + a*c^2 + b^2*c)*(a^2*b^2 + a^2*c^2 + b^2*c^2) + (a^2*c + a*b^2 + b*c^2)*(a^3*b + a*c^3 + b^3*c)
theorem ex786note (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    (a^2*b + b^2*c + c^2*a)/(a*b^2 + b*c^2 + c*a^2) ≤ (a^3*b + b^3*c + c^3*a)/(a^2*b^2 + b^2*c^2 + c^2*a^2) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have pair : (0<a ∧ 0<b) ∨ (0<b ∧ 0<c) ∨ (0<c ∧ 0<a) := by
    rcases ha.eq_or_lt with h|h
    · exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
    rcases hb.eq_or_lt with l|l
    · exact Or.inr (Or.inr ⟨by linarith,h⟩)
    exact Or.inl ⟨h,l⟩
  have hs : 0<a+b+c := by linarith
  have hx : 0<a^2*b+b^2*c+c^2*a := by rcases pair with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> positivity
  have hy : 0<a*b^2+b*c^2+c*a^2 := by rcases pair with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> positivity
  have hz : 0<a^2*b^2+b^2*c^2+c^2*a^2 := by rcases pair with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> positivity
  have g := cyclicGap Gex786note (by intros; unfold Gex786note; ring) (by intros; unfold Gex786note; ring_nf; positivity)
    (by intros; unfold Gex786note; ring_nf; positivity) a b c ha hb hc
  unfold Gex786note at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex789 (a b c : ℝ) := 4*a*(a + c)*(b + c)*(a + b + c)*(a^2 + b^2 + c^2) + 4*b*(a + b)*(a + c)*(a + b + c)*(a^2 + b^2 + c^2) + 4*c*(a + b)*(b + c)*(a + b + c)*(a^2 + b^2 + c^2) - 7*(a + b)*(a + c)*(b + c)*(a + b + c)*(a^2 + b^2 + c^2) + 3*(a + b)*(a + c)*(b + c)*(a^3 + b^3 + c^3)
theorem ex789 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    7 ≤ 3*(a^3+b^3+c^3)/((a^2+b^2+c^2)*(a+b+c))+4*(a/(a+b) + b/(b+c) + c/(c+a)) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have pair : (0<a ∧ 0<b) ∨ (0<b ∧ 0<c) ∨ (0<c ∧ 0<a) := by
    rcases ha.eq_or_lt with h|h
    · exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
    rcases hb.eq_or_lt with l|l
    · exact Or.inr (Or.inr ⟨by linarith,h⟩)
    exact Or.inl ⟨h,l⟩
  have hs : 0<a+b+c := by linarith
  have hx : 0<a^2*b+b^2*c+c^2*a := by rcases pair with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> positivity
  have hy : 0<a*b^2+b*c^2+c*a^2 := by rcases pair with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> positivity
  have hz : 0<a^2*b^2+b^2*c^2+c^2*a^2 := by rcases pair with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> positivity
  have g := cyclicGap Gex789 (by intros; unfold Gex789; ring) (by intros; unfold Gex789; ring_nf; positivity)
    (by intros; unfold Gex789; ring_nf; positivity) a b c ha hb hc
  unfold Gex789 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex789note4 (a b c : ℝ) := 42*a*(a + c)*(b + c)*(a + b + c)*(a*b + a*c + b*c) + 42*b*(a + b)*(a + c)*(a + b + c)*(a*b + a*c + b*c) + 42*c*(a + b)*(b + c)*(a + b + c)*(a*b + a*c + b*c) - 65*(a + b)*(a + c)*(b + c)*(a + b + c)*(a*b + a*c + b*c) + 16*(a + b)*(a + c)*(b + c)*(a^3 + b^3 + c^3)
theorem ex789note4 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    1+3*21/2 ≤ 8*(a^3+b^3+c^3)/((a*b+b*c+c*a)*(a+b+c))+21*(a/(a+b) + b/(b+c) + c/(c+a)) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have pair : (0<a ∧ 0<b) ∨ (0<b ∧ 0<c) ∨ (0<c ∧ 0<a) := by
    rcases ha.eq_or_lt with h|h
    · exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
    rcases hb.eq_or_lt with l|l
    · exact Or.inr (Or.inr ⟨by linarith,h⟩)
    exact Or.inl ⟨h,l⟩
  have hs : 0<a+b+c := by linarith
  have hx : 0<a^2*b+b^2*c+c^2*a := by rcases pair with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> positivity
  have hy : 0<a*b^2+b*c^2+c*a^2 := by rcases pair with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> positivity
  have hz : 0<a^2*b^2+b^2*c^2+c^2*a^2 := by rcases pair with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> positivity
  have g := cyclicGap Gex789note4 (by intros; unfold Gex789note4; ring) (by intros; unfold Gex789note4; ring_nf; positivity)
    (by intros; unfold Gex789note4; ring_nf; positivity) a b c ha hb hc
  unfold Gex789note4 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex7810base (a b c : ℝ) := -3*a*b*c*(a + b)*(a + c)*(b + c) + 2*a*(a + c)*(b + c)*(a^2*b + a*c^2 + b^2*c) + 2*b*(a + b)*(a + c)*(a^2*b + a*c^2 + b^2*c) + 2*c*(a + b)*(b + c)*(a^2*b + a*c^2 + b^2*c) - 2*(a + b)*(a + c)*(b + c)*(a^2*b + a*c^2 + b^2*c)
theorem ex7810base (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    (3*(a*b*c)/(a^2*b + b^2*c + c^2*a)-1)/2 ≤ (a/(a+b) + b/(b+c) + c/(c+a))-3/2 := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have pair : (0<a ∧ 0<b) ∨ (0<b ∧ 0<c) ∨ (0<c ∧ 0<a) := by
    rcases ha.eq_or_lt with h|h
    · exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
    rcases hb.eq_or_lt with l|l
    · exact Or.inr (Or.inr ⟨by linarith,h⟩)
    exact Or.inl ⟨h,l⟩
  have hs : 0<a+b+c := by linarith
  have hx : 0<a^2*b+b^2*c+c^2*a := by rcases pair with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> positivity
  have hy : 0<a*b^2+b*c^2+c*a^2 := by rcases pair with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> positivity
  have hz : 0<a^2*b^2+b^2*c^2+c^2*a^2 := by rcases pair with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> positivity
  have g := cyclicGap Gex7810base (by intros; unfold Gex7810base; ring) (by intros; unfold Gex7810base; ring_nf; positivity)
    (by intros; unfold Gex7810base; ring_nf; positivity) a b c ha hb hc
  unfold Gex7810base at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

-- Continuation
theorem ex7810 (a b c k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a)
    (hk : 1/2 ≤ k) :
    k*(3*(a*b*c)/(a^2*b + b^2*c + c^2*a)-1) ≤ (a/(a+b) + b/(b+c) + c/(c+a))-3/2 := by
  have pos : 0<a^2*b+b^2*c+c^2*a := by
    rcases ha.eq_or_lt with h|h
    · have : 0<b := by linarith
      have : 0<c := by linarith
      positivity
    rcases hb.eq_or_lt with l|l
    · have : 0<c := by linarith
      positivity
    positivity
  have g : 3*(a*b*c)/(a^2*b+b^2*c+c^2*a)-1 ≤ 0 := by
    apply sub_nonpos.mpr
    apply (div_le_iff₀ pos).mpr
    have t := cyclicGap (fun x y z => x^2*y+y^2*z+z^2*x-3*x*y*z) (by intros; ring)
      (by intros; ring_nf; positivity) (by intros; ring_nf; positivity) a b c ha hb hc
    dsimp only at t
    linarith
  linarith only [mul_le_mul_of_nonpos_right hk g,ex7810base a b c ha hb hc hab hbc hca]
end VAuto

#print axioms VAuto.ex784
#print axioms VAuto.ex786note
#print axioms VAuto.ex789
#print axioms VAuto.ex789note4
#print axioms VAuto.ex7810base
#print axioms VAuto.ex7810
