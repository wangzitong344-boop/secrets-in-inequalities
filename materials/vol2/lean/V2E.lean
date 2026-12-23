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
namespace V2E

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

private noncomputable def Gex224 (a b c : ℝ) := a^6 - 3*a^2*b^2*c^2 + b^6 + c^6 - 18*(a^2 - b*c)*(-a*b + c^2)*(-a*c + b^2)
theorem ex224 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    18*(a^2-b*c)*(b^2-c*a)*(c^2-a*b) ≤ a^6+b^6+c^6-3*(a*b*c)^2 := by
  have g := cyclicGap Gex224 (by intros; unfold Gex224; ring) (by
      intro x y z hx hy hz
      unfold Gex224
      rcases le_total z x with s|s
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ x = z+k from ⟨x-z, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ z = x+k from ⟨z-x, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gex224
      rcases le_total z x with s|s
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ x = z+k from ⟨x-z, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ z = x+k from ⟨z-x, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity) a b c ha hb hc
  unfold Gex224 at g
  linarith only [g]

private noncomputable def Gex242 (a b c : ℝ) := a^3 - 3*a*b*c + b^3 + c^3 - 4*(-a + c)*(a - b)*(b - c)
theorem ex242 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    4*(a-b)*(b-c)*(c-a) ≤ (a^3+b^3+c^3)-3*(a*b*c) := by
  have g := cyclicGap Gex242 (by intros; unfold Gex242; ring) (by
      intro x y z hx hy hz
      unfold Gex242
      ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gex242
      rcases le_total y x with s|s
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ x = y+k from ⟨x-y, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ y = x+k from ⟨y-x, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity) a b c ha hb hc
  unfold Gex242 at g
  linarith only [g]

private noncomputable def Gex243 (a b c : ℝ) := 2*(a + b)^3*(a + c) - (a + b)^3*(b + c) - (a + b)^2*(a + c)*(b + c) - (a + b)*(a + c)^3 - (a + b)*(a + c)^2*(b + c) - (a + b)*(a + c)*(b + c)^2 + 2*(a + b)*(b + c)^3 + 2*(a + c)^3*(b + c) - (a + c)*(b + c)^3
theorem ex243 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (t1 : a<b+c) (t2 : b<c+a) (t3 : c<a+b) :
    (a+b+c)+(b^2/a + c^2/b + a^2/c) ≤ 2*(a^2/b + b^2/c + c^2/a) := by
  have g := cyclicGap Gex243 (by intros; unfold Gex243; ring) (by
      intro x y z hx hy hz
      unfold Gex243
      ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gex243
      rcases le_total y x with s|s
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ x = y+k from ⟨x-y, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ y = x+k from ⟨y-x, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity) ((b+c-a)/2) ((c+a-b)/2) ((a+b-c)/2) (by linarith) (by linarith) (by linarith)
  unfold Gex243 at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg g (show 0 ≤ a*b*c by positivity)]

private noncomputable def Gex253 (a b c : ℝ) := -27*a^2*b - 27*a*b*c - 27*a*c^2 - 27*b^2*c + 4*(a + b + c)^3
theorem ex253 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    27*((a^2*b + b^2*c + c^2*a)+(a*b*c)) ≤ 4*(a+b+c)^3 := by
  have g := cyclicGap Gex253 (by intros; unfold Gex253; ring) (by
      intro x y z hx hy hz
      unfold Gex253
      rcases le_total y x with s|s
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ x = y+k from ⟨x-y, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ y = x+k from ⟨y-x, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gex253
      ring_nf; positivity) a b c ha hb hc
  unfold Gex253 at g
  linarith only [g]

private noncomputable def Gexq10 (a b c : ℝ) := -27*a^3*b - 27*a^2*b^2 - 27*a^2*c^2 - 27*a*b*c*(a + b + c) - 27*a*c^3 - 27*b^3*c - 27*b^2*c^2 + 4*(a + b + c)^4
theorem exq10 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    27*((a^3*b+a^2*b^2 + b^3*c+b^2*c^2 + c^3*a+c^2*a^2)+(a+b+c)*(a*b*c)) ≤ 4*(a+b+c)^4 := by
  have g := cyclicGap Gexq10 (by intros; unfold Gexq10; ring) (by
      intro x y z hx hy hz
      unfold Gexq10
      rcases le_total y x with s|s
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ x = y+k from ⟨x-y, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ y = x+k from ⟨y-x, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gexq10
      ring_nf; positivity) a b c ha hb hc
  unfold Gexq10 at g
  linarith only [g]

private noncomputable def Gexq14 (a b c : ℝ) := -27*(3*a^2 + c*(a + b + c))*(a*(a + b + c) + 3*b^2)*(b*(a + b + c) + 3*c^2) + 13*(a + b + c)^6
theorem exq14 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    27*(a*(a+b+c)+3*b^2)*(b*(a+b+c)+3*c^2)*(c*(a+b+c)+3*a^2) ≤ 13*(a+b+c)^6 := by
  have g := cyclicGap Gexq14 (by intros; unfold Gexq14; ring) (by
      intro x y z hx hy hz
      unfold Gexq14
      rcases le_total y x with s|s
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ x = y+k from ⟨x-y, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ y = x+k from ⟨y-x, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gexq14
      ring_nf; positivity) a b c ha hb hc
  unfold Gexq14 at g
  linarith only [g]

private noncomputable def Gexq15 (a b c : ℝ) := -7*a*(a + 11*b + 9*c)*(9*a + b + 11*c) - 7*b*(9*a + b + 11*c)*(11*a + 9*b + c) - 7*c*(a + 11*b + 9*c)*(11*a + 9*b + c) + (a + 11*b + 9*c)*(9*a + b + 11*c)*(11*a + 9*b + c)
theorem exq15 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hs : 0<a+b+c) :
    (a/(11*a+9*b+c) + b/(11*b+9*c+a) + c/(11*c+9*a+b)) ≤ 1/7 := by
  have hn : 0<a ∨ 0<b ∨ 0<c := by by_contra! h; linarith
  have h2 : 0<a^2+b^2+c^2 := by rcases hn with h|h|h <;> positivity
  have h3 : 0<a^3+b^3+c^3 := by rcases hn with h|h|h <;> positivity
  have h4 : 0<a^4+b^4+c^4 := by rcases hn with h|h|h <;> positivity
  have g := cyclicGap Gexq15 (by intros; unfold Gexq15; ring) (by
      intro x y z hx hy hz
      unfold Gexq15
      rcases le_total x y with s|s
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ y = x+k from ⟨y-x, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ x = y+k from ⟨x-y, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        rcases le_total y d6 with s|s
        · obtain ⟨d8, ed8⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d6 = y+k from ⟨d6-y, sub_nonneg.mpr s, by ring⟩)
          rw [ed8.2]
          have hd8 := ed8.1
          ring_nf; positivity
        · obtain ⟨d8, ed8⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ y = d6+k from ⟨y-d6, sub_nonneg.mpr s, by ring⟩)
          rw [ed8.2]
          have hd8 := ed8.1
          ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gexq15
      ring_nf; positivity) a b c ha hb hc
  unfold Gexq15 at g
  have h5 : 0<11*a+9*b+c := by linarith
  have h6 : 0<11*b+9*c+a := by linarith
  have h7 : 0<11*c+9*a+b := by linarith
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

end V2E

#print axioms V2E.ex224
#print axioms V2E.ex242
#print axioms V2E.ex243
#print axioms V2E.ex253
#print axioms V2E.exq10
#print axioms V2E.exq14
#print axioms V2E.exq15
