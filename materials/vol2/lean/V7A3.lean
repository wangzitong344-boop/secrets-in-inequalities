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
namespace V7APP3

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

theorem ex777_4 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    1/4*(3*(a^2*b+b^2*c+c^2*a)/((a*b+b*c+c*a)*(a+b+c))-1) ≥ a/(a+b)+b/(b+c)+c/(c+a)-3/2 := by
  have hs : 0 < a+b+c := by linarith
  have hac : 0 < a+c := by linarith
  have h1 : 0 < c+2*b := by linarith
  have h2 : 0 < a+2*c := by linarith
  have h3 : 0 < b+2*a := by linarith
  have hq : 0 < a*b+b*c+c*a := by
    rcases ha.eq_or_lt with h|h
    · have hbp : 0 < b := by linarith
      have hcp : 0 < c := by linarith
      have hbc' := mul_pos hbp hcp
      nlinarith
    · nlinarith [mul_pos h hbc, mul_nonneg hb hc]
  let P := fun a b c : ℝ => (3*(a^2*b+b^2*c+c^2*a)-(a*b+b*c+c*a)*(a+b+c))*(a+b)*(b+c)*(c+a)-2*(a-b)*(c-a)*(c-b)*(a*b+b*c+c*a)*(a+b+c)
  have hp : 0 ≤ P a b c := by
    apply cyclicGap P _ _ _ a b c ha hb hc
    · intro a b c; dsimp [P]; ring
    · intro x y z hx hy hz; dsimp [P]; ring_nf; positivity
    · intro x y z hx hy hz; dsimp [P]; ring_nf; positivity
  change (a/(a+b)+b/(b+c)+c/(c+a)-3/2) ≤ (1/4*(3*(a^2*b+b^2*c+c^2*a)/((a*b+b*c+c*a)*(a+b+c))-1))
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right (show (0:ℝ) < 4*(a+b)*(b+c)*(c+a)*((a*b+b*c+c*a)*(a+b+c)) by positivity)]
  convert hp using 1
  dsimp [P]
  field_simp
  <;> ring

theorem ex777_2 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    1/2*(3*(a^2*b+b^2*c+c^2*a)/((a*b+b*c+c*a)*(a+b+c))-1) ≥ a/(a+b)+b/(b+c)+c/(c+a)-3/2 := by
  have hs : 0 < a+b+c := by linarith
  have hac : 0 < a+c := by linarith
  have h1 : 0 < c+2*b := by linarith
  have h2 : 0 < a+2*c := by linarith
  have h3 : 0 < b+2*a := by linarith
  have hq : 0 < a*b+b*c+c*a := by
    rcases ha.eq_or_lt with h|h
    · have hbp : 0 < b := by linarith
      have hcp : 0 < c := by linarith
      have hbc' := mul_pos hbp hcp
      nlinarith
    · nlinarith [mul_pos h hbc, mul_nonneg hb hc]
  let P := fun a b c : ℝ => (3*(a^2*b+b^2*c+c^2*a)-(a*b+b*c+c*a)*(a+b+c))*(a+b)*(b+c)*(c+a)-1*(a-b)*(c-a)*(c-b)*(a*b+b*c+c*a)*(a+b+c)
  have hp : 0 ≤ P a b c := by
    apply cyclicGap P _ _ _ a b c ha hb hc
    · intro a b c; dsimp [P]; ring
    · intro x y z hx hy hz; dsimp [P]; ring_nf; positivity
    · intro x y z hx hy hz; dsimp [P]; ring_nf; positivity
  change (a/(a+b)+b/(b+c)+c/(c+a)-3/2) ≤ (1/2*(3*(a^2*b+b^2*c+c^2*a)/((a*b+b*c+c*a)*(a+b+c))-1))
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right (show (0:ℝ) < 2*(a+b)*(b+c)*(c+a)*((a*b+b*c+c*a)*(a+b+c)) by positivity)]
  convert hp using 1
  dsimp [P]
  field_simp
  <;> ring

theorem ex777 (a b c k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) (hl : 1/4≤k) (hu : k≤1/2) :
    k*(3*(a^2*b+b^2*c+c^2*a)/((a*b+b*c+c*a)*(a+b+c))-1) ≥
    a/(a+b)+b/(b+c)+c/(c+a)-3/2 := by
  have h₁ := ex777_4 a b c ha hb hc hab hbc hca
  have h₂ := ex777_2 a b c ha hb hc hab hbc hca
  rcases le_total 0 (3*(a^2*b+b^2*c+c^2*a)/((a*b+b*c+c*a)*(a+b+c))-1) with h|h
  · exact h₁.trans (mul_le_mul_of_nonneg_right hl h)
  · exact h₂.trans (mul_le_mul_of_nonpos_right hu h)

end V7APP3

#print axioms V7APP3.ex777_4
#print axioms V7APP3.ex777_2
#print axioms V7APP3.ex777
