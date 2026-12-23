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
namespace V2F
private theorem four (G : ℝ → ℝ → ℝ → ℝ → ℝ)
    (rot : ∀ a b c d, G a b c d = G b c d a)
    (p0 : ∀ x y z w : ℝ, 0≤x → 0≤y → 0≤z → 0≤w → 0≤G (x+y+z+w) (y+z+w) (z+w) w)
    (p1 : ∀ x y z w : ℝ, 0≤x → 0≤y → 0≤z → 0≤w → 0≤G (x+y+z+w) (z+w) (y+z+w) w)
    (p2 : ∀ x y z w : ℝ, 0≤x → 0≤y → 0≤z → 0≤w → 0≤G (y+z+w) (x+y+z+w) (z+w) w)
    (p3 : ∀ x y z w : ℝ, 0≤x → 0≤y → 0≤z → 0≤w → 0≤G (z+w) (x+y+z+w) (y+z+w) w)
    (p4 : ∀ x y z w : ℝ, 0≤x → 0≤y → 0≤z → 0≤w → 0≤G (y+z+w) (z+w) (x+y+z+w) w)
    (p5 : ∀ x y z w : ℝ, 0≤x → 0≤y → 0≤z → 0≤w → 0≤G (z+w) (y+z+w) (x+y+z+w) w)
    (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) : 0≤G a b c d := by
  have h0 (a b c d : ℝ) (h1 : b≤a) (h2 : c≤b) (h3 : d≤c) (h4 : 0≤d) : 0≤G a b c d := by
    convert p0 (a-b) (b-c) (c-d) d (by linarith) (by linarith) (by linarith) h4 using 2 <;> ring
  have h1' (a b c d : ℝ) (h1 : c≤a) (h2 : b≤c) (h3 : d≤b) (h4 : 0≤d) : 0≤G a b c d := by
    convert p1 (a-c) (c-b) (b-d) d (by linarith) (by linarith) (by linarith) h4 using 2 <;> ring
  have h2' (a b c d : ℝ) (h1 : a≤b) (h2 : c≤a) (h3 : d≤c) (h4 : 0≤d) : 0≤G a b c d := by
    convert p2 (b-a) (a-c) (c-d) d (by linarith) (by linarith) (by linarith) h4 using 2 <;> ring
  have h3' (a b c d : ℝ) (h1 : c≤b) (h2 : a≤c) (h3 : d≤a) (h4 : 0≤d) : 0≤G a b c d := by
    convert p3 (b-c) (c-a) (a-d) d (by linarith) (by linarith) (by linarith) h4 using 2 <;> ring
  have h4' (a b c d : ℝ) (h1 : a≤c) (h2 : b≤a) (h3 : d≤b) (h4 : 0≤d) : 0≤G a b c d := by
    convert p4 (c-a) (a-b) (b-d) d (by linarith) (by linarith) (by linarith) h4 using 2 <;> ring
  have h5 (a b c d : ℝ) (h1 : b≤c) (h2 : a≤b) (h3 : d≤a) (h4 : 0≤d) : 0≤G a b c d := by
    convert p5 (c-b) (b-a) (a-d) d (by linarith) (by linarith) (by linarith) h4 using 2 <;> ring
  have aux (a b c d : ℝ) (h1 : d≤a) (h2 : d≤b) (h3 : d≤c) (h4 : 0≤d) : 0≤G a b c d := by
    rcases le_total b a with u|u
    · rcases le_total c b with v|v
      · exact h0 a b c d u v h3 h4
      rcases le_total c a with w|w
      · exact h1' a b c d w v h2 h4
      exact h4' a b c d w u h2 h4
    rcases le_total c a with v|v
    · exact h2' a b c d u v h3 h4
    rcases le_total c b with w|w
    · exact h3' a b c d w v h1 h4
    exact h5 a b c d w u h1 h4
  rcases le_total a b with ab|ab <;> rcases le_total c d with cd|cd
  · rcases le_total a c with h|h
    · rw [rot]; exact aux b c d a (by linarith) (by linarith) (by linarith) ha
    · rw [rot]; rw [rot]; rw [rot]; exact aux d a b c (by linarith) (by linarith) (by linarith) hc
  · rcases le_total a d with h|h
    · rw [rot]; exact aux b c d a (by linarith) (by linarith) (by linarith) ha
    · exact aux a b c d (by linarith) (by linarith) (by linarith) hd
  · rcases le_total b c with h|h
    · rw [rot]; rw [rot]; exact aux c d a b (by linarith) (by linarith) (by linarith) hb
    · rw [rot]; rw [rot]; rw [rot]; exact aux d a b c (by linarith) (by linarith) (by linarith) hc
  · rcases le_total b d with h|h
    · rw [rot]; rw [rot]; exact aux c d a b (by linarith) (by linarith) (by linarith) hb
    · exact aux a b c d (by linarith) (by linarith) (by linarith) hd

private noncomputable def Gex254b (a b c d : ℝ) := 27*(a+b+c+d)^4 - (256*((a^3*b+b^3*c+c^3*d+d^3*a)+23*(a*b*c*d)))
theorem ex254b (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    256*((a^3*b+b^3*c+c^3*d+d^3*a)+23*(a*b*c*d)) ≤ 27*(a+b+c+d)^4 := by
  apply sub_nonneg.mp
  apply four Gex254b (by intros; unfold Gex254b; ring) 
    (by
      intro x y z w hx hy hz hw
      unfold Gex254b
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
      intro x y z w hx hy hz hw
      unfold Gex254b
      ring_nf; positivity)
    (by
      intro x y z w hx hy hz hw
      unfold Gex254b
      ring_nf; positivity)
    (by
      intro x y z w hx hy hz hw
      unfold Gex254b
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
      intro x y z w hx hy hz hw
      unfold Gex254b
      ring_nf; positivity)
    (by
      intro x y z w hx hy hz hw
      unfold Gex254b
      ring_nf; positivity)
    a b c d ha hb hc hd

private noncomputable def Gex255 (a b c d : ℝ) := 4*(a+b+c+d)^3 - (27*(a*b*(b+c)+b*c*(c+d)+c*d*(d+a)+d*a*(a+b)))
theorem ex255 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    27*(a*b*(b+c)+b*c*(c+d)+c*d*(d+a)+d*a*(a+b)) ≤ 4*(a+b+c+d)^3 := by
  apply sub_nonneg.mp
  apply four Gex255 (by intros; unfold Gex255; ring) 
    (by
      intro x y z w hx hy hz hw
      unfold Gex255
      ring_nf; positivity)
    (by
      intro x y z w hx hy hz hw
      unfold Gex255
      ring_nf; positivity)
    (by
      intro x y z w hx hy hz hw
      unfold Gex255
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
      intro x y z w hx hy hz hw
      unfold Gex255
      ring_nf; positivity)
    (by
      intro x y z w hx hy hz hw
      unfold Gex255
      ring_nf; positivity)
    (by
      intro x y z w hx hy hz hw
      unfold Gex255
      rcases le_total y x with s|s
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ x = y+k from ⟨x-y, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ y = x+k from ⟨y-x, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity)
    a b c d ha hb hc hd

private noncomputable def Gex254a (a b c d : ℝ) := (a+b+c+d)^4 - (64*(a^2*b*c+b^2*c*d+c^2*d*a+d^2*a*b))
theorem ex254a (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    64*(a^2*b*c+b^2*c*d+c^2*d*a+d^2*a*b) ≤ (a+b+c+d)^4 := by
  apply sub_nonneg.mp
  apply four Gex254a (by intros; unfold Gex254a; ring) 
    (by
      intro x y z w hx hy hz hw
      unfold Gex254a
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
      intro x y z w hx hy hz hw
      unfold Gex254a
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
      intro x y z w hx hy hz hw
      unfold Gex254a
      ring_nf; positivity)
    (by
      intro x y z w hx hy hz hw
      unfold Gex254a
      ring_nf; positivity)
    (by
      intro x y z w hx hy hz hw
      unfold Gex254a
      ring_nf; positivity)
    (by
      intro x y z w hx hy hz hw
      unfold Gex254a
      ring_nf; positivity)
    a b c d ha hb hc hd

private noncomputable def Gex242note (a b c d : ℝ) := (a^4+b^4+c^4+d^4)-4*(a*b*c*d) - (2*(a-b)*(b-c)*(c-d)*(d-a))
theorem ex242note (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    2*(a-b)*(b-c)*(c-d)*(d-a) ≤ (a^4+b^4+c^4+d^4)-4*(a*b*c*d) := by
  apply sub_nonneg.mp
  apply four Gex242note (by intros; unfold Gex242note; ring) 
    (by
      intro x y z w hx hy hz hw
      unfold Gex242note
      ring_nf; positivity)
    (by
      intro x y z w hx hy hz hw
      unfold Gex242note
      ring_nf; positivity)
    (by
      intro x y z w hx hy hz hw
      unfold Gex242note
      ring_nf; positivity)
    (by
      intro x y z w hx hy hz hw
      unfold Gex242note
      ring_nf; positivity)
    (by
      intro x y z w hx hy hz hw
      unfold Gex242note
      ring_nf; positivity)
    (by
      intro x y z w hx hy hz hw
      unfold Gex242note
      ring_nf; positivity)
    a b c d ha hb hc hd

end V2F

#print axioms V2F.ex254b
#print axioms V2F.ex255
#print axioms V2F.ex254a
#print axioms V2F.ex242note
