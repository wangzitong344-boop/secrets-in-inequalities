import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 30000000
set_option maxRecDepth 8000
namespace V2AC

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


private noncomputable def Gexq20 (a b c : ℝ) := 6*(29*a*b + 29*a*c + 29*b*c + 21*(-a + 2*c)^2)*(29*a*b + 29*a*c + 29*b*c + 21*(2*a - b)^2)*(29*a*b + 29*a*c + 29*b*c + 21*(2*b - c)^2) - (29*a*b + 29*a*c + 29*b*c + 21*(-a + 2*c)^2)*(29*a*b + 29*a*c + 29*b*c + 21*(2*a - b)^2)*(67*a*b + 67*a*c + 67*b*c + 15*(2*b - c)^2) - (29*a*b + 29*a*c + 29*b*c + 21*(-a + 2*c)^2)*(29*a*b + 29*a*c + 29*b*c + 21*(2*b - c)^2)*(67*a*b + 67*a*c + 67*b*c + 15*(2*a - b)^2) - (29*a*b + 29*a*c + 29*b*c + 21*(2*a - b)^2)*(29*a*b + 29*a*c + 29*b*c + 21*(2*b - c)^2)*(67*a*b + 67*a*c + 67*b*c + 15*(-a + 2*c)^2)
theorem exq20 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    ((5*(3*((a*b+b*c+c*a)+(2*a-b)^2))+52*(a*b+b*c+c*a))/(14*(3*((a*b+b*c+c*a)+(2*a-b)^2))+16*(a*b+b*c+c*a)) + (5*(3*((a*b+b*c+c*a)+(2*b-c)^2))+52*(a*b+b*c+c*a))/(14*(3*((a*b+b*c+c*a)+(2*b-c)^2))+16*(a*b+b*c+c*a)) + (5*(3*((a*b+b*c+c*a)+(2*c-a)^2))+52*(a*b+b*c+c*a))/(14*(3*((a*b+b*c+c*a)+(2*c-a)^2))+16*(a*b+b*c+c*a))) ≤ 3 := by
  have g := cyclicGap Gexq20 (by intros; unfold Gexq20; ring) (by
      intro x y z hx hy hz
      unfold Gexq20
      ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gexq20
      rcases le_total x y with s|s
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ y = x+k from ⟨y-x, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ x = y+k from ⟨x-y, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gexq20 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]
private theorem bd (x : ℝ) :
    1/√(1+x^2) ≤ (√3/2)*((5*(3*(1+x^2))+52*1)/(14*(3*(1+x^2))+16*1)) := by
  rw [←mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow _ (√(1+x^2)), sq_sqrt (by positivity),mul_pow (√3/2),div_pow,sq_sqrt (by norm_num)]
  have h := mul_nonneg (sq_nonneg (3*(1+x^2)-4)) (show 0≤25*(3*(1+x^2))-64 by nlinarith [sq_nonneg x])
  linarith only [h]
theorem q20 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a*b+b*c+c*a=1) :
    1/√(1+(2*a-b)^2)+1/√(1+(2*b-c)^2)+1/√(1+(2*c-a)^2) ≤ 3*√3/2 := by
  have m := exq20 a b c ha hb hc
  rw [h] at m
  linarith only [mul_le_mul_of_nonneg_left m (show 0≤√3/2 by positivity),bd (2*a-b),bd (2*b-c),bd (2*c-a)]
end V2AC

#print axioms V2AC.exq20
#print axioms V2AC.q20
