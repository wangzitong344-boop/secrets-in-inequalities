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
namespace VSplit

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

private noncomputable def Gex782note (a b c : ℝ) := 4*(a + b)^2*(a + c)*((a + b)*(a + c) + (a + b)*(b + c) + (a + c)*(b + c)) - 3*(a + b)*(a + c)*(b + c)*((a + b)*(a + c) + (a + b)*(b + c) + (a + c)*(b + c)) - 9*(a + b)*(a + c)*(b + c)*((a + b)^2 + (a + c)^2 + (b + c)^2) + 4*(a + b)*(b + c)^2*((a + b)*(a + c) + (a + b)*(b + c) + (a + c)*(b + c)) + 4*(a + c)^2*(b + c)*((a + b)*(a + c) + (a + b)*(b + c) + (a + c)*(b + c))
theorem ex782note (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (t1 : a<b+c) (t2 : b<c+a) (t3 : c<a+b) :
    9*(a^2+b^2+c^2)/(4*(a*b+b*c+c*a))+3/4 ≤ (a/b + b/c + c/a) := by
  have g := cyclicGap Gex782note (by intros; unfold Gex782note; ring) (by intros; unfold Gex782note; ring_nf; positivity)
    (by
      intro x y z hx hy hz
      rcases le_total y x with hu1 | hu1
      · obtain ⟨d1, hd1, rfl⟩ := exists_nonneg_add_of_le hu1
        unfold Gex782note; ring_nf; positivity
      · obtain ⟨d1, hd1, rfl⟩ := exists_nonneg_add_of_le hu1
        unfold Gex782note; ring_nf; positivity) ((b+c-a)/2) ((c+a-b)/2) ((a+b-c)/2) (by linarith) (by linarith) (by linarith)
  unfold Gex782note at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex785 (a b c : ℝ) := (a^2 + b^2 + c^2)*(a^2*b^2 + a^2*c^2 + b^2*c^2) - 4*(a*b + a*c + b*c)*(a^2*b^2 + a^2*c^2 + b^2*c^2) + 3*(a*b + a*c + b*c)*(a^3*b + a*c^3 + b^3*c)
theorem ex785 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    4 ≤ (a^2+b^2+c^2)/(a*b+b*c+c*a)+3*(a^3*b + b^3*c + c^3*a)/(a^2*b^2 + b^2*c^2 + c^2*a^2) := by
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
  have g := cyclicGap Gex785 (by intros; unfold Gex785; ring) (by intros; unfold Gex785; ring_nf; positivity)
    (by
      intro x y z hx hy hz
      rcases le_total y x with hu1 | hu1
      · obtain ⟨d1, hd1, rfl⟩ := exists_nonneg_add_of_le hu1
        unfold Gex785; ring_nf; positivity
      · obtain ⟨d1, hd1, rfl⟩ := exists_nonneg_add_of_le hu1
        unfold Gex785; ring_nf; positivity) a b c ha hb hc
  unfold Gex785 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex789note3 (a b c : ℝ) := 8*a^3 + 54*a*(a + c)*(b + c) + 8*b^3 + 54*b*(a + b)*(a + c) + 8*c^3 + 54*c*(a + b)*(b + c) - 84*(a + b)*(a + c)*(b + c)
theorem ex789note3 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    28 ≤ 8*(a^3+b^3+c^3)/(3*((a+b)*(b+c)*(c+a)))+18*(a/(a+b) + b/(b+c) + c/(c+a)) := by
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
  have g := cyclicGap Gex789note3 (by intros; unfold Gex789note3; ring) (by intros; unfold Gex789note3; ring_nf; positivity)
    (by
      intro x y z hx hy hz
      rcases le_total y x with hu1 | hu1
      · obtain ⟨d1, hd1, rfl⟩ := exists_nonneg_add_of_le hu1
        unfold Gex789note3; ring_nf; positivity
      · obtain ⟨d1, hd1, rfl⟩ := exists_nonneg_add_of_le hu1
        unfold Gex789note3; ring_nf; positivity) a b c ha hb hc
  unfold Gex789note3 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg g (show 0 ≤ (a+b)*(b+c)*(c+a) by positivity)]

end VSplit

#print axioms VSplit.ex782note
#print axioms VSplit.ex785
#print axioms VSplit.ex789note3
