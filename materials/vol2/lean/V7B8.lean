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
namespace V7B8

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

theorem ex786_note_best (k : ℝ) (h : ∀ a b c : ℝ, 0<a → 0<b → 0<c →
    (a+b)/(b+c)+(b+c)/(c+a)+(c+a)/(a+b)+k*(a^3*b+b^3*c+c^3*a)/(a^2*b^2+b^2*c^2+c^2*a^2)
      ≥ 3+k) : k ≤ 3*√3/2-1 := by
  let b := √3
  have hb : 0<b := by dsimp [b]; positivity
  have hsq : b^2=3 := Real.sq_sqrt (by norm_num)
  let g := fun c : ℝ =>
    ((1+b)^2*(c+1)+(b+c)^2*(1+b)+(c+1)^2*(b+c)-(3+k)*(1+b)*(b+c)*(c+1))*
      (b^2+b^2*c^2+c^2)+k*(b+b^3*c+c^3)*(1+b)*(b+c)*(c+1)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hpos : Set.Ioi (0:ℝ) ⊆ {c | 0 ≤ g c} := by
    intro c hc
    change 0 < c at hc
    change 0 ≤ g c
    have hu := mul_nonneg (sub_nonneg.mpr (h 1 b c one_pos hb hc))
      (show 0 ≤ (1+b)*(b+c)*(c+1)*(1^2*b^2+b^2*c^2+c^2*1^2) by positivity)
    convert hu using 1
    dsimp [g]
    field_simp
    ring
  have h0 : 0 ≤ g 0 := by
    have hcl := closure_minimal hpos (isClosed_le continuous_const hg)
    rw [closure_Ioi] at hcl
    exact hcl (Set.left_mem_Ici)
  have he : g 0 = 6*(3*b/2-1-k) := by
    dsimp [g]
    linear_combination (b^3+b^2*(-k-1)+3*b-2*k-2)*hsq
  rw [he] at h0
  change k ≤ 3*b/2-1
  linarith only [h0]

end V7B8

#print axioms V7B8.ex786_note_best
