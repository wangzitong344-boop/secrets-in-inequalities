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
namespace V7B5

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

theorem ex786 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h1 : 0<a+b) (h2 : 0<b+c) (h3 : 0<c+a) :
    (a+b)/(b+c)+(b+c)/(c+a)+(c+a)/(a+b)+(3*√3/2-1)*(a^2*b+b^2*c+c^2*a)/(a*b^2+b*c^2+c*a^2)
      ≥ 3+(3*√3/2-1) := by
  let P := fun t a b c : ℝ =>
    2*((a+b)^2*(c+a)+(b+c)^2*(a+b)+(c+a)^2*(b+c)-3*(a+b)*(b+c)*(c+a))*
      (a*b^2+b*c^2+c*a^2)+(3*t-2)*((a^2*b+b^2*c+c^2*a)-(a*b^2+b*c^2+c*a^2))*(a+b)*(b+c)*(c+a)
  have hsq := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have hhi : √3 ≤ 26/15 := by nlinarith
  let d := 26/15-√3
  have hd : 0≤d := sub_nonneg.mpr hhi
  have he : 26/15-d=√3 := by dsimp [d]; ring
  have aux (a b c x : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0≤c)
      (hac : c ≤ a) (hbc : c ≤ b) (hx : 0 ≤ x) (h : b=x+a) : 0 ≤ P (√3) a b c := by
    let J := 3*√3*a^3+2*b^3-3*√3*a*b^2
    let K := fun t : ℝ => 2*a^4+3*t*a^3*b-4*a^2*b^2-(3*t-2)*a*b^3+2*b^4
    let Z := a^5-a^4*b+a^3*b*c+a^2*b^3-a^2*b^2*c-a*b^4-a*b^3*c+b^5+b^4*c
    have hj : 0 ≤ J := by
      convert (show 0 ≤ (b-√3*a)^2*(2*b+√3*a) by positivity) using 1
      dsimp [J]
      linear_combination -a^3*√3*hsq
    have hk : 0 ≤ K (√3) := by
      let W := (x-29*a/50)^2*(291*a^2/50+349*a*x/50+2*x^2)
      have hw : 0 ≤ W := by dsimp [W]; positivity
      have hs : 0 ≤ K (26/15-d)-W := by
        dsimp [K,W]
        rw [h]
        ring_nf
        positivity
      rw [he] at hs
      exact hw.trans (sub_nonneg.mp hs)
    have hz : 0 ≤ Z := by dsimp [Z]; rw [h]; ring_nf; positivity
    have hm : 0 ≤ b^2+a^2-c^2 := by nlinarith
    have hca := sub_nonneg.mpr hac
    have hcb := sub_nonneg.mpr hbc
    rw [← mul_nonneg_iff_of_pos_right (show (0:ℝ)<a^2*b^2 by positivity)]
    convert (show 0 ≤ 2*c^2*(b^2+a^2-c^2)*(a+b)*(a*b^2+b*c^2+c*a^2)*(a-b)^2+
      (a-c)*(b-c)*(c+a)*(b^2*J*a*b+c*K (√3)*a*b+2*c^2*Z) by positivity) using 1
    dsimp [J,K,Z,P]
    ring
  have hp : 0 ≤ P (√3) a b c := by
    apply cyclicGap (P (√3)) _ _ _ a b c ha hb hc
    · intro u v w; dsimp [P]; ring
    · intro x y z hx hy hz; dsimp [P]; ring_nf; positivity
    · intro x y z hx hy hz
      rcases (add_nonneg hy hz).eq_or_lt with h|h
      · have hez : z=0 := by linarith
        rw [← h, hez]
        simp [P]
      exact aux (y+z) (x+y+z) z x h (by linarith) hz (by linarith) (by linarith) hx (by ring)
  have hq2 : 0<a*b^2+b*c^2+c*a^2 := by
    rcases ha.eq_or_lt with h|h
    · have hb' : 0<b := by linarith
      have hc' : 0<c := by linarith
      positivity
    · rcases hb.eq_or_lt with hh|hh
      · have hc' : 0<c := by linarith
        positivity
      · positivity
  apply le_of_sub_nonneg
  rw [← mul_nonneg_iff_of_pos_right (show (0:ℝ)<2*(a+b)*(b+c)*(c+a)*(a*b^2+b*c^2+c*a^2) by positivity)]
  convert hp using 1
  dsimp [P]
  field_simp
  ring

end V7B5

#print axioms V7B5.ex786
