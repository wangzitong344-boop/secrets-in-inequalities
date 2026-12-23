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
namespace V2C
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

private noncomputable def Gex225 (a b c d : ℝ) := 64*(a^2+b^2+c^2+d^2)*(a+b+c+d)^2+16*(4*a-(a+b+c+d))*(4*b-(a+b+c+d))*(4*c-(a+b+c+d))*(4*d-(a+b+c+d)) - (16*(a+b+c+d)^4)
theorem ex225 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    16*(a+b+c+d)^4 ≤ 64*(a^2+b^2+c^2+d^2)*(a+b+c+d)^2+16*(4*a-(a+b+c+d))*(4*b-(a+b+c+d))*(4*c-(a+b+c+d))*(4*d-(a+b+c+d)) := by
  apply sub_nonneg.mp
  apply four Gex225 (by intros; unfold Gex225; ring) (by intros; unfold Gex225; ring) 
    (by
      intro x y z w hx hy hz hw
      unfold Gex225
      ring_nf; positivity)
    a b c d ha hb hc hd

private noncomputable def Gex231 (a b c d : ℝ) := (a+b+c+d)^4+176*(a*b*c*d) - (27*(a*b*c+b*c*d+c*d*a+d*a*b)*(a+b+c+d))
theorem ex231 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    27*(a*b*c+b*c*d+c*d*a+d*a*b)*(a+b+c+d) ≤ (a+b+c+d)^4+176*(a*b*c*d) := by
  apply sub_nonneg.mp
  apply four Gex231 (by intros; unfold Gex231; ring) (by intros; unfold Gex231; ring) 
    (by
      intro x y z w hx hy hz hw
      unfold Gex231
      ring_nf; positivity)
    a b c d ha hb hc hd

private noncomputable def Gex257 (a b c d : ℝ) := (a^4+b^4+c^4+d^4)+2*(a*b*c*d) - ((a^2*b^2+b^2*c^2+c^2*d^2+d^2*a^2)+a^2*c^2+b^2*d^2)
theorem ex257 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    (a^2*b^2+b^2*c^2+c^2*d^2+d^2*a^2)+a^2*c^2+b^2*d^2 ≤ (a^4+b^4+c^4+d^4)+2*(a*b*c*d) := by
  apply sub_nonneg.mp
  apply four Gex257 (by intros; unfold Gex257; ring) (by intros; unfold Gex257; ring) 
    (by
      intro x y z w hx hy hz hw
      unfold Gex257
      ring_nf; positivity)
    a b c d ha hb hc hd

private noncomputable def Gex233 (a b c d : ℝ) := 125*(a+b+c+d)^4+131*256*(a*b*c*d) - (((a+b+c+d)+12*a)*((a+b+c+d)+12*b)*((a+b+c+d)+12*c)*((a+b+c+d)+12*d))
theorem ex233 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    ((a+b+c+d)+12*a)*((a+b+c+d)+12*b)*((a+b+c+d)+12*c)*((a+b+c+d)+12*d) ≤ 125*(a+b+c+d)^4+131*256*(a*b*c*d) := by
  apply sub_nonneg.mp
  apply four Gex233 (by intros; unfold Gex233; ring) (by intros; unfold Gex233; ring) 
    (by
      intro x y z w hx hy hz hw
      unfold Gex233
      ring_nf; positivity)
    a b c d ha hb hc hd

private noncomputable def Gex258 (a b c d : ℝ) := 2*(a^4+b^4+c^4+d^4)+4*(a*b*c*d) - ((a^3*(b+c+d)+b^3*(c+d+a)+c^3*(d+a+b)+d^3*(a+b+c)))
theorem ex258 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    (a^3*(b+c+d)+b^3*(c+d+a)+c^3*(d+a+b)+d^3*(a+b+c)) ≤ 2*(a^4+b^4+c^4+d^4)+4*(a*b*c*d) := by
  apply sub_nonneg.mp
  apply four Gex258 (by intros; unfold Gex258; ring) (by intros; unfold Gex258; ring) 
    (by
      intro x y z w hx hy hz hw
      unfold Gex258
      ring_nf; positivity)
    a b c d ha hb hc hd

private noncomputable def Gq29 (a b c d : ℝ) := 2*(a+b+c+d)^3 - ((a^3+b^3+c^3+d^3)*2+5*(a+b+c+d)*(a*b+a*c+a*d+b*c+b*d+c*d))
theorem q29 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    (a^3+b^3+c^3+d^3)*2+5*(a+b+c+d)*(a*b+a*c+a*d+b*c+b*d+c*d) ≤ 2*(a+b+c+d)^3 := by
  apply sub_nonneg.mp
  apply four Gq29 (by intros; unfold Gq29; ring) (by intros; unfold Gq29; ring) 
    (by
      intro x y z w hx hy hz hw
      unfold Gq29
      ring_nf; positivity)
    a b c d ha hb hc hd

private noncomputable def Gq33 (a b c d : ℝ) := 16*((a+b+c+d)-a)*((a+b+c+d)-b)*((a+b+c+d)-c)*((a+b+c+d)-d)*(a*b*c+b*c*d+c*d*a+d*a*b) - (81*(a*b*c*d)*(a+b+c+d)^3)
theorem q33 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    81*(a*b*c*d)*(a+b+c+d)^3 ≤ 16*((a+b+c+d)-a)*((a+b+c+d)-b)*((a+b+c+d)-c)*((a+b+c+d)-d)*(a*b*c+b*c*d+c*d*a+d*a*b) := by
  apply sub_nonneg.mp
  apply four Gq33 (by intros; unfold Gq33; ring) (by intros; unfold Gq33; ring) 
    (by
      intro x y z w hx hy hz hw
      unfold Gq33
      ring_nf; positivity)
    a b c d ha hb hc hd

end V2C

#print axioms V2C.ex225
#print axioms V2C.ex231
#print axioms V2C.ex257
#print axioms V2C.ex233
#print axioms V2C.ex258
#print axioms V2C.q29
#print axioms V2C.q33
