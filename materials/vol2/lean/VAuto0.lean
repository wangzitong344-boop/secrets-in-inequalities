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

private noncomputable def Gex512 (a b c : ℝ) := -a*b*c*(a + b + c)^3 + 3*(a^2*b + a*c^2 + b^2*c)*(a^2*c + a*b^2 + b*c^2)
theorem ex512 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (a*b*c)*(a+b+c)^3 ≤ 3*(a^2*b + b^2*c + c^2*a)*(a*b^2 + b*c^2 + c*a^2) := by
  have g := cyclicGap Gex512 (by intros; unfold Gex512; ring) (by intros; unfold Gex512; ring_nf; positivity)
    (by intros; unfold Gex512; ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gex512 at g
  linarith only [g]

private noncomputable def Gex515hom (a b c : ℝ) := (a^2 + b^2)*(a^2 + c^2)*(b^2 + c^2)*(a + b + c)^2 - 8*(a^2*b^2 + a^2*c^2 + b^2*c^2)^2
theorem ex515hom (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    8*(a^2*b^2 + b^2*c^2 + c^2*a^2)^2 ≤ (a+b+c)^2*(a^2+b^2)*(b^2+c^2)*(c^2+a^2) := by
  have g := cyclicGap Gex515hom (by intros; unfold Gex515hom; ring) (by intros; unfold Gex515hom; ring_nf; positivity)
    (by intros; unfold Gex515hom; ring_nf; positivity) a b c ha hb hc
  unfold Gex515hom at g
  linarith only [g]

private noncomputable def Gex517 (a b c : ℝ) := -a*(a + b)*(a + c)*(b + c)*(a*b + c^2)*(a*c + b^2) - b*(a + b)*(a + c)*(a^2 + b*c)*(b + c)*(a*b + c^2) - c*(a + b)*(a + c)*(a^2 + b*c)*(b + c)*(a*c + b^2) + (a + b)*(a + c)*(a^2 + b*c)*(a*b + c^2)*(a*c + b^2) + (a + b)*(a^2 + b*c)*(b + c)*(a*b + c^2)*(a*c + b^2) + (a + c)*(a^2 + b*c)*(b + c)*(a*b + c^2)*(a*c + b^2)
theorem ex517 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (a/(a^2+b*c) + b/(b^2+c*a) + c/(c^2+a*b)) ≤ (1/(a+b) + 1/(b+c) + 1/(c+a)) := by
  have g := cyclicGap Gex517 (by intros; unfold Gex517; ring) (by intros; unfold Gex517; ring_nf; positivity)
    (by intros; unfold Gex517; ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gex517 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex534 (a b c : ℝ) := (-a + b)*(a + c)*(b + c)^2 + (a + b)^2*(a - c)*(b + c) + (a + b)*(a + c)^2*(-b + c)
theorem ex534 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (t1 : a<b+c) (t2 : b<c+a) (t3 : c<a+b) :
    0 ≤ (a^2*b*(a-b) + b^2*c*(b-c) + c^2*a*(c-a)) := by
  have g := cyclicGap Gex534 (by intros; unfold Gex534; ring) (by intros; unfold Gex534; ring_nf; positivity)
    (by intros; unfold Gex534; ring_nf; positivity) ((b+c-a)/2) ((c+a-b)/2) ((a+b-c)/2) (by linarith) (by linarith) (by linarith)
  unfold Gex534 at g
  linarith only [g]

private noncomputable def Gex535 (a b c : ℝ) := (-a + b)*(a + b)^3*(b + c) + (a + b)*(a - c)*(a + c)^3 + (a + c)*(-b + c)*(b + c)^3
theorem ex535 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (t1 : a<b+c) (t2 : b<c+a) (t3 : c<a+b) :
    0 ≤ (a^2*(b/c-1) + b^2*(c/a-1) + c^2*(a/b-1)) := by
  have g := cyclicGap Gex535 (by intros; unfold Gex535; ring) (by intros; unfold Gex535; ring_nf; positivity)
    (by intros; unfold Gex535; ring_nf; positivity) ((b+c-a)/2) ((c+a-b)/2) ((a+b-c)/2) (by linarith) (by linarith) (by linarith)
  unfold Gex535 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

end VAuto

#print axioms VAuto.ex512
#print axioms VAuto.ex515hom
#print axioms VAuto.ex517
#print axioms VAuto.ex534
#print axioms VAuto.ex535
