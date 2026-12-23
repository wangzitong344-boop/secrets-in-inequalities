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
namespace V7APP5

private theorem ordered4 (G : ℝ → ℝ → ℝ → ℝ → ℝ)
    (r : ∀ a b c d, G a b c d = G b c d a)
    (s : ∀ a b c d, G a b c d = G b a c d)
    (p : ∀ x y z w, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ w → 0 ≤ G (x+y+z+w) (y+z+w) (z+w) w)
    (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : 0 ≤ G a b c d := by
  have t (x y z w) : G x y z w = G x z y w :=
    (r x y z w).trans ((s y z w x).trans (r x z y w).symm)
  have u (x y z w) : G x y z w = G x y w z :=
    (r x y z w).trans ((t y z w x).trans (r x y w z).symm)
  have f (x y z w : ℝ) (hw : 0 ≤ w) (h1 : z ≤ y) (h2 : w ≤ z) (h3 : w ≤ x)
      (h4 : z ≤ x) : 0 ≤ G x y z w := by
    rcases le_total y x with h | h
    · convert p (x-y) (y-z) (z-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr h1)
        (sub_nonneg.mpr h2) hw using 2 <;> ring
    · rw [s]
      convert p (y-x) (x-z) (z-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr h4)
        (sub_nonneg.mpr h2) hw using 2 <;> ring
  have g (x y z w : ℝ) (hw : 0 ≤ w) (h1 : y ≤ x) (h2 : w ≤ z) (h3 : w ≤ y) :
      0 ≤ G x y z w := by
    rcases le_total z y with h | h
    · exact f x y z w hw h h2 (h3.trans h1) (h.trans h1)
    · rw [t]
      exact f x z y w hw h h3 (h3.trans h1) h1
  have j (x y z w : ℝ) (hw : 0 ≤ w) (h1 : w ≤ x) (h2 : w ≤ y) (h3 : w ≤ z) :
      0 ≤ G x y z w := by
    rcases le_total y x with h | h
    · exact g x y z w hw h h3 h2
    · rw [s]
      exact g y x z w hw h h3 h1
  have m (x y z w : ℝ) (hz : 0 ≤ z) (hw : 0 ≤ w) (h1 : z ≤ x) (h2 : z ≤ y) :
      0 ≤ G x y z w := by
    rcases le_total w z with h | h
    · exact j x y z w hw (h.trans h1) (h.trans h2) h
    · rw [u]
      exact j x y w z hz h1 h2 h
  have n (x y z w : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (h1 : y ≤ x) :
      0 ≤ G x y z w := by
    rcases le_total z y with h | h
    · exact m x y z w hz hw (h.trans h1) h
    · rw [t]
      exact m x z y w hy hw h1 h
  rcases le_total b a with h | h
  · exact n a b c d hb hc hd h
  · rw [s]
    exact n b a c d ha hc hd h

theorem ex733 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a+b+c+d=1) :
    a*b*c+b*c*d+c*d*a+d*a*b ≤ 1/27+176/27*a*b*c*d := by
  let P := fun a b c d : ℝ =>
    (a+b+c+d)^4+176*a*b*c*d-27*(a+b+c+d)*(a*b*c+b*c*d+c*d*a+d*a*b)
  have hp : 0 ≤ P a b c d := by
    apply ordered4 P _ _ _ a b c d ha hb hc hd
    · intro a b c d; dsimp [P]; ring
    · intro a b c d; dsimp [P]; ring
    · intro x y z w hx hy hz hw; dsimp [P]; ring_nf; positivity
  dsimp [P] at hp
  rw [h] at hp
  linarith

theorem ex736 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a^2+b^2+c^2+d^2=1) :
    a*b+b*c+c*d+d*a+a*c+b*d ≥
      24*(a^2*b^2*c^2+b^2*c^2*d^2+c^2*d^2*a^2+d^2*a^2*b^2) := by
  let P := fun a b c d : ℝ =>
    (a*b+b*c+c*d+d*a+a*c+b*d)*(a^2+b^2+c^2+d^2)^2-
      24*(a^2*b^2*c^2+b^2*c^2*d^2+c^2*d^2*a^2+d^2*a^2*b^2)
  have hp : 0 ≤ P a b c d := by
    apply ordered4 P _ _ _ a b c d ha hb hc hd
    · intro a b c d; dsimp [P]; ring
    · intro a b c d; dsimp [P]; ring
    · intro x y z w hx hy hz hw; dsimp [P]; ring_nf; positivity
  dsimp [P] at hp
  rw [h] at hp
  linarith

end V7APP5

#print axioms V7APP5.ex733
#print axioms V7APP5.ex736
