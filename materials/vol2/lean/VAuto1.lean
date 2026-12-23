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

private noncomputable def Gex536hom (a b c : ℝ) := -16*(a^2 + b*c)*(a*b + c^2) - 16*(a^2 + b*c)*(a*c + b^2) - 16*(a*b + c^2)*(a*c + b^2) + 3*(a + b + c)^4
theorem ex536hom (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    16*((a^2+b*c)*(b^2+c*a) + (b^2+c*a)*(c^2+a*b) + (c^2+a*b)*(a^2+b*c)) ≤ 3*(a+b+c)^4 := by
  have g := cyclicGap Gex536hom (by intros; unfold Gex536hom; ring) (by intros; unfold Gex536hom; ring_nf; positivity)
    (by intros; unfold Gex536hom; ring_nf; positivity) a b c ha hb hc
  unfold Gex536hom at g
  linarith only [g]

private noncomputable def Gex543hom (a b c : ℝ) := (a + b + c)*(a^3 + 9*a*b*c + b^3 + c^3) - 4*(a*b + a*c + b*c)^2
theorem ex543hom (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    4*(a*b+b*c+c*a)^2 ≤ (a+b+c)*((a^3+b^3+c^3)+9*(a*b*c)) := by
  have g := cyclicGap Gex543hom (by intros; unfold Gex543hom; ring) (by intros; unfold Gex543hom; ring_nf; positivity)
    (by intros; unfold Gex543hom; ring_nf; positivity) a b c ha hb hc
  unfold Gex543hom at g
  linarith only [g]

private noncomputable def Gex778 (a b c : ℝ) := -3*a^5*b*c^2 - 3*a^2*b^5*c - 3*a*b^2*c^5 + (a^3*c + a*b^3 + b*c^3)^2
theorem ex778 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    3*(a^3/b + b^3/c + c^3/a) ≤ (a^2/b + b^2/c + c^2/a)^2 := by
  have g := cyclicGap Gex778 (by intros; unfold Gex778; ring) (by intros; unfold Gex778; ring_nf; positivity)
    (by intros; unfold Gex778; ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gex778 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg g (show 0 ≤ a*b*c by positivity)]

private noncomputable def Gex782 (a b c : ℝ) := (a + b)^2*(a + c)*((a + b)*(a + c) + (a + b)*(b + c) + (a + c)*(b + c)) - (a + b)*(a + c)*(b + c)*((a + b)*(a + c) + (a + b)*(b + c) + (a + c)*(b + c)) - 2*(a + b)*(a + c)*(b + c)*((a + b)^2 + (a + c)^2 + (b + c)^2) + (a + b)*(b + c)^2*((a + b)*(a + c) + (a + b)*(b + c) + (a + c)*(b + c)) + (a + c)^2*(b + c)*((a + b)*(a + c) + (a + b)*(b + c) + (a + c)*(b + c))
theorem ex782 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (t1 : a<b+c) (t2 : b<c+a) (t3 : c<a+b) :
    2*(a^2+b^2+c^2)/(a*b+b*c+c*a)+1 ≤ (a/b + b/c + c/a) := by
  have g := cyclicGap Gex782 (by intros; unfold Gex782; ring) (by intros; unfold Gex782; ring_nf; positivity)
    (by intros; unfold Gex782; ring_nf; positivity) ((b+c-a)/2) ((c+a-b)/2) ((a+b-c)/2) (by linarith) (by linarith) (by linarith)
  unfold Gex782 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex783 (a b c : ℝ) := -2*(a + b)^2*(a + c)*(b + c)*(a + 2*b + c)*(2*a + b + c) + (a + b)^2*(a + c)*(a + b + 2*c)*(a + 2*b + c)*(2*a + b + c) - 2*(a + b)*(a + c)^2*(b + c)*(a + b + 2*c)*(2*a + b + c) - 2*(a + b)*(a + c)*(b + c)^2*(a + b + 2*c)*(a + 2*b + c) + (a + b)*(b + c)^2*(a + b + 2*c)*(a + 2*b + c)*(2*a + b + c) + (a + c)^2*(b + c)*(a + b + 2*c)*(a + 2*b + c)*(2*a + b + c)
theorem ex783 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (t1 : a<b+c) (t2 : b<c+a) (t3 : c<a+b) :
    (2*a/(b+c) + 2*b/(c+a) + 2*c/(a+b)) ≤ (a/b + b/c + c/a) := by
  have g := cyclicGap Gex783 (by intros; unfold Gex783; ring) (by intros; unfold Gex783; ring_nf; positivity)
    (by intros; unfold Gex783; ring_nf; positivity) ((b+c-a)/2) ((c+a-b)/2) ((a+b-c)/2) (by linarith) (by linarith) (by linarith)
  unfold Gex783 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

-- Continuation
theorem ex543 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    8*(a*b+b*c+c*a) ≤ a^3+b^3+c^3+4*(a+b+c)+9*a*b*c := by
  by_cases h : 0 < a+b+c
  · apply le_of_mul_le_mul_left _ h
    linarith only [ex543hom a b c ha hb hc,sq_nonneg (a+b+c-(a*b+b*c+c*a))]
  have aa : a=0 := by linarith
  have bb : b=0 := by linarith
  have cc : c=0 := by linarith
  simp [aa,bb,cc]
end VAuto

#print axioms VAuto.ex536hom
#print axioms VAuto.ex543hom
#print axioms VAuto.ex778
#print axioms VAuto.ex782
#print axioms VAuto.ex783
#print axioms VAuto.ex543
