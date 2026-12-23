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
namespace V2G
private theorem four (G : ℝ → ℝ → ℝ → ℝ → ℝ)
    (rot : ∀ a b c d, G a b c d = G b c d a)
    (sw : ∀ a b c d, G a b c d = G b a c d)
    (p0 : ∀ x y z w : ℝ, 0≤x → 0≤y → 0≤z → 0≤w → 0≤G (x+y+z+w) (y+z+w) (z+w) w)
    (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) : 0≤G a b c d := by
  have sw2 (a b c d : ℝ) : G a b c d = G a c b d := by
    rw [rot a b c d, sw b c d a, ←rot a c b d]
  have h0 (a b c d : ℝ) (h1 : b≤a) (h2 : c≤b) (h3 : d≤c) (h4 : 0≤d) : 0≤G a b c d := by
    convert p0 (a-b) (b-c) (c-d) d (by linarith) (by linarith) (by linarith) h4 using 2 <;> ring
  have h1' (a b c d : ℝ) (h1 : c≤a) (h2 : b≤c) (h3 : d≤b) (h4 : 0≤d) : 0≤G a b c d := by
    rw [sw2 a b c d]
    convert p0 (a-c) (c-b) (b-d) d (by linarith) (by linarith) (by linarith) h4 using 2 <;> ring
  have h2' (a b c d : ℝ) (h1 : a≤b) (h2 : c≤a) (h3 : d≤c) (h4 : 0≤d) : 0≤G a b c d := by
    rw [sw a b c d]
    convert p0 (b-a) (a-c) (c-d) d (by linarith) (by linarith) (by linarith) h4 using 2 <;> ring
  have h3' (a b c d : ℝ) (h1 : c≤b) (h2 : a≤c) (h3 : d≤a) (h4 : 0≤d) : 0≤G a b c d := by
    rw [sw a b c d]
    rw [sw2 b a c d]
    convert p0 (b-c) (c-a) (a-d) d (by linarith) (by linarith) (by linarith) h4 using 2 <;> ring
  have h4' (a b c d : ℝ) (h1 : a≤c) (h2 : b≤a) (h3 : d≤b) (h4 : 0≤d) : 0≤G a b c d := by
    rw [sw2 a b c d]
    rw [sw a c b d]
    convert p0 (c-a) (a-b) (b-d) d (by linarith) (by linarith) (by linarith) h4 using 2 <;> ring
  have h5 (a b c d : ℝ) (h1 : b≤c) (h2 : a≤b) (h3 : d≤a) (h4 : 0≤d) : 0≤G a b c d := by
    rw [sw2 a b c d]
    rw [sw a c b d]
    rw [sw2 c a b d]
    convert p0 (c-b) (b-a) (a-d) d (by linarith) (by linarith) (by linarith) h4 using 2 <;> ring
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

private noncomputable def Gq32 (a b c d : ℝ) := 2*((a+b+c+d)^4+447*(a*b*c*d))*(a*b*c+b*c*d+c*d*a+d*a*b) - (63*(a*b*c*d)*(a+b+c+d)^3)
theorem q32 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    63*(a*b*c*d)*(a+b+c+d)^3 ≤ 2*((a+b+c+d)^4+447*(a*b*c*d))*(a*b*c+b*c*d+c*d*a+d*a*b) := by
  apply sub_nonneg.mp
  apply four Gq32 (by intros; unfold Gq32; ring) (by intros; unfold Gq32; ring) 
    (by
      intro x y z w hx hy hz hw
      unfold Gq32
      rcases le_total w x with s|s
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ x = w+k from ⟨x-w, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ w = x+k from ⟨w-x, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity)
    a b c d ha hb hc hd

end V2G

#print axioms V2G.q32
