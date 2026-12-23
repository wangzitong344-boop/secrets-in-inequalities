import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000
namespace V2U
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

private noncomputable def Gq28 (a b c d : ℝ) := ((a+b+c+d)^2-(a^2+b^2+c^2+d^2))*(a^2+b^2+c^2+d^2)^2-48*(a^2*b^2*c^2+b^2*c^2*d^2+c^2*d^2*a^2+d^2*a^2*b^2)
theorem q28 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (h : a+b+c+d=4) :
    4+a*b*c+b*c*d+c*d*a+d*a*b ≤ 2*(√a+√b+√c+√d) := by
  have M := four Gq28 (by intros; unfold Gq28; ring) (by intros; unfold Gq28; ring)
    (by intros; unfold Gq28; ring_nf; positivity)
    (√a) (√b) (√c) (√d) (by positivity) (by positivity) (by positivity) (by positivity)
  unfold Gq28 at M
  rw [sq_sqrt ha, sq_sqrt hb, sq_sqrt hc, sq_sqrt hd, h] at M
  let A := √a+√b+√c+√d
  have hA : 0≤A := by unfold A; positivity
  have h1 : 4≤A^2 := by
    unfold A
    rw [← h]
    have u : 0 ≤ (√a+√b+√c+√d)^2 - ((√a)^2+(√b)^2+(√c)^2+(√d)^2) := by ring_nf; positivity
    rw [sq_sqrt ha, sq_sqrt hb, sq_sqrt hc, sq_sqrt hd] at u
    linarith only [u]
  have h2 : A^2≤16 := by
    have u := add_nonneg (add_nonneg (sq_nonneg (√a-√b)) (sq_nonneg (√c-√d))) (add_nonneg
      (add_nonneg (sq_nonneg (√a-√c)) (sq_nonneg (√a-√d)))
      (add_nonneg (sq_nonneg (√b-√c)) (sq_nonneg (√b-√d))))
    unfold A
    linarith only [u, sq_sqrt ha,sq_sqrt hb,sq_sqrt hc,sq_sqrt hd,h]
  have k : 2≤A := by nlinarith only [hA,h1]
  have l : A≤4 := by nlinarith only [h2]
  change _ ≤ 2*A
  change 0≤ (A^2-4)*4^2 - 48*(a*b*c+b*c*d+c*d*a+d*a*b) at M
  linarith only [M, mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr l)]
end V2U

#print axioms V2U.q28
