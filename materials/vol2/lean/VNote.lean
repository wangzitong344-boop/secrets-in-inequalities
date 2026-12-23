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
namespace VNote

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

private noncomputable def Gex789note5 (a b c : ℝ) := 1893660542*a*(a + c)*(b + c)*(a^2*b + a*c^2 + b^2*c) + 1893660542*b*(a + b)*(a + c)*(a^2*b + a*c^2 + b^2*c) + 1893660542*c*(a + b)*(b + c)*(a^2*b + a*c^2 + b^2*c) + 100000000*(a + b)*(a + c)*(b + c)*(a^3 + b^3 + c^3) - 2940490813*(a + b)*(a + c)*(b + c)*(a^2*b + a*c^2 + b^2*c)
theorem ex789note5 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    1+3/2*1893660542/100000000 ≤ (a^3+b^3+c^3)/(a^2*b + b^2*c + c^2*a)+1893660542/100000000*(a/(a+b) + b/(b+c) + c/(c+a)) := by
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
  have g := cyclicGap Gex789note5 (by intros; unfold Gex789note5; ring) (by intros; unfold Gex789note5; ring_nf; positivity)
    (by
      intro x y z hx hy hz
      by_cases h59825 : 100000*x ≤ 59825*y
      · obtain ⟨u,v,hu,hv,ex,ey⟩ : ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
            x=0*u+59825*v ∧ y=100000*u+100000*v := by
          refine ⟨(59825*y-100000*x)/5982500000, (100000*x-0*y)/5982500000, ?_, ?_, ?_, ?_⟩
          · linarith
          · linarith
          · ring
          · ring
        rw [ex,ey]
        unfold Gex789note5
        ring_nf
        positivity
      by_cases h59826 : 100000*x ≤ 59826*y
      · obtain ⟨u,v,hu,hv,ex,ey⟩ : ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
            x=59825*u+59826*v ∧ y=100000*u+100000*v := by
          refine ⟨(59826*y-100000*x)/100000, (100000*x-59825*y)/100000, ?_, ?_, ?_, ?_⟩
          · linarith
          · linarith
          · ring
          · ring
        rw [ex,ey]
        unfold Gex789note5
        ring_nf
        positivity
      by_cases h100000 : 100000*x ≤ 100000*y
      · obtain ⟨u,v,hu,hv,ex,ey⟩ : ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
            x=59826*u+100000*v ∧ y=100000*u+100000*v := by
          refine ⟨(100000*y-100000*x)/4017400000, (100000*x-59826*y)/4017400000, ?_, ?_, ?_, ?_⟩
          · linarith
          · linarith
          · ring
          · ring
        rw [ex,ey]
        unfold Gex789note5
        ring_nf
        positivity
      · obtain ⟨u,v,hu,hv,ex,ey⟩ : ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
            x=100000*u+1*v ∧ y=100000*u+0*v := by
          refine ⟨(1*y-0*x)/100000, (100000*x-100000*y)/100000, ?_, ?_, ?_, ?_⟩
          · linarith
          · linarith
          · ring
          · ring
        rw [ex,ey]
        unfold Gex789note5
        ring_nf
        positivity) a b c ha hb hc
  unfold Gex789note5 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

end VNote

#print axioms VNote.ex789note5
