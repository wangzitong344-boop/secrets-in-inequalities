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
namespace Extra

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

private noncomputable def Gex133 (a b c : ℝ) := -3*(a + b)*(a + c)*(b + c)*(a^3 + b^3 + c^3) + 2*(a + b)*(a + c)*(a^2 + b^2 + c^2)*(b^2 - b*c + c^2) + 2*(a + b)*(b + c)*(a^2 + b^2 + c^2)*(a^2 - a*c + c^2) + 2*(a + c)*(b + c)*(a^2 + b^2 + c^2)*(a^2 - a*b + b^2)
theorem ex133 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    3*(a^3+b^3+c^3)/(2*(a^2+b^2+c^2)) ≤ ((a^2-a*b+b^2)/(a+b) + (b^2-b*c+c^2)/(b+c) + (c^2-c*a+a^2)/(c+a)) := by
  have g := cyclicGap Gex133 (by intros; unfold Gex133; ring) (by
      intro x y z hx hy hz
      rcases le_total z x with hu1 | hu1
      · obtain ⟨d1, hd1, rfl⟩ := exists_nonneg_add_of_le hu1
        unfold Gex133; ring_nf; positivity
      · obtain ⟨d1, hd1, rfl⟩ := exists_nonneg_add_of_le hu1
        unfold Gex133; ring_nf; positivity)
    (by
      intro x y z hx hy hz
      rcases le_total z x with hu1 | hu1
      · obtain ⟨d1, hd1, rfl⟩ := exists_nonneg_add_of_le hu1
        unfold Gex133; ring_nf; positivity
      · obtain ⟨d1, hd1, rfl⟩ := exists_nonneg_add_of_le hu1
        unfold Gex133; ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gex133 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex134hom (a b c : ℝ) := 81*a^4 + 81*b^4 + 81*c^4 + 2*(a + b + c)^4 + 3*(a + b + c)^2*(a^2 + b^2 + c^2) - 54*(a + b + c)*(a^3 + b^3 + c^3)
theorem ex134hom (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    18*(a+b+c)*(a^3+b^3+c^3) ≤ 27*(a^4+b^4+c^4)+(a+b+c)^2*(a^2+b^2+c^2)+2*(a+b+c)^4/3 := by
  have g := cyclicGap Gex134hom (by intros; unfold Gex134hom; ring) (by
      intro x y z hx hy hz
      rcases le_total z y with hu1 | hu1
      · obtain ⟨d1, hd1, rfl⟩ := exists_nonneg_add_of_le hu1
        rcases le_total z d1 with hu2 | hu2
        · obtain ⟨d2, hd2, rfl⟩ := exists_nonneg_add_of_le hu2
          rcases le_total z d2 with hu3 | hu3
          · obtain ⟨d3, hd3, rfl⟩ := exists_nonneg_add_of_le hu3
            unfold Gex134hom; ring_nf; positivity
          · obtain ⟨d3, hd3, rfl⟩ := exists_nonneg_add_of_le hu3
            rcases le_total d3 x with hu4 | hu4
            · obtain ⟨d4, hd4, rfl⟩ := exists_nonneg_add_of_le hu4
              unfold Gex134hom; ring_nf; positivity
            · obtain ⟨d4, hd4, rfl⟩ := exists_nonneg_add_of_le hu4
              unfold Gex134hom; ring_nf; positivity
        · obtain ⟨d2, hd2, rfl⟩ := exists_nonneg_add_of_le hu2
          rcases le_total d1 x with hu3 | hu3
          · obtain ⟨d3, hd3, rfl⟩ := exists_nonneg_add_of_le hu3
            unfold Gex134hom; ring_nf; positivity
          · obtain ⟨d3, hd3, rfl⟩ := exists_nonneg_add_of_le hu3
            unfold Gex134hom; ring_nf; positivity
      · obtain ⟨d1, hd1, rfl⟩ := exists_nonneg_add_of_le hu1
        unfold Gex134hom; ring_nf; positivity)
    (by
      intro x y z hx hy hz
      rcases le_total z y with hu1 | hu1
      · obtain ⟨d1, hd1, rfl⟩ := exists_nonneg_add_of_le hu1
        rcases le_total z d1 with hu2 | hu2
        · obtain ⟨d2, hd2, rfl⟩ := exists_nonneg_add_of_le hu2
          rcases le_total z d2 with hu3 | hu3
          · obtain ⟨d3, hd3, rfl⟩ := exists_nonneg_add_of_le hu3
            unfold Gex134hom; ring_nf; positivity
          · obtain ⟨d3, hd3, rfl⟩ := exists_nonneg_add_of_le hu3
            rcases le_total d3 x with hu4 | hu4
            · obtain ⟨d4, hd4, rfl⟩ := exists_nonneg_add_of_le hu4
              unfold Gex134hom; ring_nf; positivity
            · obtain ⟨d4, hd4, rfl⟩ := exists_nonneg_add_of_le hu4
              unfold Gex134hom; ring_nf; positivity
        · obtain ⟨d2, hd2, rfl⟩ := exists_nonneg_add_of_le hu2
          rcases le_total d1 x with hu3 | hu3
          · obtain ⟨d3, hd3, rfl⟩ := exists_nonneg_add_of_le hu3
            unfold Gex134hom; ring_nf; positivity
          · obtain ⟨d3, hd3, rfl⟩ := exists_nonneg_add_of_le hu3
            unfold Gex134hom; ring_nf; positivity
      · obtain ⟨d1, hd1, rfl⟩ := exists_nonneg_add_of_le hu1
        unfold Gex134hom; ring_nf; positivity) a b c ha hb hc
  unfold Gex134hom at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex138 (a b c : ℝ) := -5*a*b*(a^2 + 3*b^2 + c^2)*(3*a^2 + b^2 + c^2) - 5*a*c*(a^2 + b^2 + 3*c^2)*(3*a^2 + b^2 + c^2) - 5*b*c*(a^2 + b^2 + 3*c^2)*(a^2 + 3*b^2 + c^2) + 3*(a^2 + b^2 + 3*c^2)*(a^2 + 3*b^2 + c^2)*(3*a^2 + b^2 + c^2)
theorem ex138 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hs : 0<a+b+c) :
    (a*b/(a^2+b^2+3*c^2) + b*c/(b^2+c^2+3*a^2) + c*a/(c^2+a^2+3*b^2)) ≤ 3/5 := by
  have hn : 0<a ∨ 0<b ∨ 0<c := by by_contra! h; linarith
  have h2 : 0<a^2+b^2+c^2 := by rcases hn with h|h|h <;> positivity
  have h3 : 0<a^3+b^3+c^3 := by rcases hn with h|h|h <;> positivity
  have h4 : 0<a^4+b^4+c^4 := by rcases hn with h|h|h <;> positivity
  have g := cyclicGap Gex138 (by intros; unfold Gex138; ring) (by
      intro x y z hx hy hz
      rcases le_total z x with hu1 | hu1
      · obtain ⟨d1, hd1, rfl⟩ := exists_nonneg_add_of_le hu1
        unfold Gex138; ring_nf; positivity
      · obtain ⟨d1, hd1, rfl⟩ := exists_nonneg_add_of_le hu1
        rcases le_total d1 y with hu2 | hu2
        · obtain ⟨d2, hd2, rfl⟩ := exists_nonneg_add_of_le hu2
          unfold Gex138; ring_nf; positivity
        · obtain ⟨d2, hd2, rfl⟩ := exists_nonneg_add_of_le hu2
          rcases le_total d2 y with hu3 | hu3
          · obtain ⟨d3, hd3, rfl⟩ := exists_nonneg_add_of_le hu3
            unfold Gex138; ring_nf; positivity
          · obtain ⟨d3, hd3, rfl⟩ := exists_nonneg_add_of_le hu3
            unfold Gex138; ring_nf; positivity)
    (by
      intro x y z hx hy hz
      rcases le_total z x with hu1 | hu1
      · obtain ⟨d1, hd1, rfl⟩ := exists_nonneg_add_of_le hu1
        unfold Gex138; ring_nf; positivity
      · obtain ⟨d1, hd1, rfl⟩ := exists_nonneg_add_of_le hu1
        rcases le_total d1 y with hu2 | hu2
        · obtain ⟨d2, hd2, rfl⟩ := exists_nonneg_add_of_le hu2
          unfold Gex138; ring_nf; positivity
        · obtain ⟨d2, hd2, rfl⟩ := exists_nonneg_add_of_le hu2
          rcases le_total d2 y with hu3 | hu3
          · obtain ⟨d3, hd3, rfl⟩ := exists_nonneg_add_of_le hu3
            unfold Gex138; ring_nf; positivity
          · obtain ⟨d3, hd3, rfl⟩ := exists_nonneg_add_of_le hu3
            unfold Gex138; ring_nf; positivity) a b c ha hb hc
  unfold Gex138 at g
  have hp0 : 0<a^2+b^2+3*c^2 := by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c]
  have hp1 : 0<b^2+c^2+3*a^2 := by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c]
  have hp2 : 0<c^2+a^2+3*b^2 := by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c]
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

end Extra

#print axioms Extra.ex133
#print axioms Extra.ex134hom
#print axioms Extra.ex138
