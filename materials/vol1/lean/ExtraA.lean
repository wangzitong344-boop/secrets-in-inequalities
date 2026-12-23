import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
open Finset
namespace VolOneA

def gap671 (a b c : ℝ) := 16*(a^2+b^2+c^2)^6-27*(a^4+b^4+c^4)*(a^2*(b+c)^2 + b^2*(c+a)^2 + c^2*(a+b)^2)^2
private theorem case671_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap671 (x+y+z) (y+z) z := by
  unfold gap671
  ring_nf
  positivity
private theorem case671_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap671 (y+z) (x+y+z) z := by
  unfold gap671
  ring_nf
  positivity
theorem nonneg671 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap671 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap671 u v w := by
    rcases le_total v u with h | h
    · convert case671_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case671_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap671
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap671
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap671
      ring


theorem q67_note (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (3/2)*Real.sqrt (Real.sqrt ((a^4+b^4+c^4)/3)) ≤ a^2/(b+c)+b^2/(c+a)+c^2/(a+b) := by
  let U := a^2/(b+c)+b^2/(c+a)+c^2/(a+b)
  let S := a^2+b^2+c^2
  let T := a^2*(b+c)^2+b^2*(c+a)^2+c^2*(a+b)^2
  have hu : 0 < U := by unfold U; positivity
  have hs : 0 < S := by unfold S; positivity
  have ht : 0 < T := by unfold T; positivity
  have one (x y : ℝ) (hy : 0 < y) :
      3*S^2*U*x^2 ≤ 2*S^3*(x^2/y)+U^3*x^2*y^2 := by
    rw [← mul_div_assoc, div_add', le_div_iff₀ hy] <;>
      linarith only [show 0 ≤ x^2*(S-y*U)^2*(2*S+y*U) by positivity,hy]
  have hh : S^3 ≤ U^2*T := by
    apply le_of_mul_le_mul_left _ hu
    calc
      _ = 3*S^2*U*a^2+3*S^2*U*b^2+3*S^2*U*c^2-2*S^3*(a^2/(b+c)+b^2/(c+a)+c^2/(a+b)) := by unfold U S; ring
      _ ≤ _ := by
        rw [show U*(U^2*T) = U^3*a^2*(b+c)^2+U^3*b^2*(c+a)^2+U^3*c^2*(a+b)^2 by unfold T; ring]
        linarith only [one a (b+c) (by positivity),one b (c+a) (by positivity),one c (a+b) (by positivity)]
  have g := nonneg671 a b c ha.le hb.le hc.le
  unfold gap671 at g
  have hf : 27/16*(a^4+b^4+c^4) ≤ U^4 := by
    apply le_of_mul_le_mul_right _ (show 0 < T^2 by positivity)
    have h := pow_le_pow_left₀ (show 0 ≤ S^3 by positivity) hh 2
    unfold T S at *
    linear_combination h+g/16
  apply le_of_sq_le_sq _ hu.le
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  convert hf using 1 <;> ring


def gap681 (a b c : ℝ) := 13*(a+b+c)^6+27*a*b*c*(a+b+c)^3-27*(a*(a+b+c)+3*b^2)*(b*(b+c+a)+3*c^2)*(c*(c+a+b)+3*a^2)-1458*a^2*b^2*c^2
private theorem case681_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap681 (x+y+z) (y+z) z := by
  unfold gap681
  rcases le_total y x with h | h
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
private theorem case681_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap681 (y+z) (x+y+z) z := by
  unfold gap681
  ring_nf
  positivity
theorem nonneg681 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap681 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap681 u v w := by
    rcases le_total v u with h | h
    · convert case681_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case681_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap681
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap681
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap681
      ring


theorem q68_note1 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=3) :
    (a+b^2)*(b+c^2)*(c+a^2) ≤ 13+a*b*c*(1-2*a*b*c) := by
  have g := nonneg681 a b c ha hb hc
  unfold gap681 at g
  rw [show b+c+a=3 by linarith,show c+a+b=3 by linarith,hs] at g
  linarith only [g]

def gap682 (a b c : ℝ) := 13*(a+b+c)^6-27*(a*(a+b+c)+3*b^2)*(b*(b+c+a)+3*c^2)*(c*(c+a+b)+3*a^2)
private theorem case682_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap682 (x+y+z) (y+z) z := by
  unfold gap682
  rcases le_total y x with h | h
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
private theorem case682_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap682 (y+z) (x+y+z) z := by
  unfold gap682
  ring_nf
  positivity
theorem nonneg682 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap682 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap682 u v w := by
    rcases le_total v u with h | h
    · convert case682_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case682_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap682
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap682
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap682
      ring


theorem q68_note2 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=3) :
    (a+b^2)*(b+c^2)*(c+a^2) ≤ 13 := by
  have g := nonneg682 a b c ha hb hc
  unfold gap682 at g
  rw [show b+c+a=3 by linarith,show c+a+b=3 by linarith,hs] at g
  linarith only [g]



theorem ex516_note (n : ℕ) (a b : ℕ → ℝ) (hb : ∀ i<n,0<b i)
    (hd : ∀ i, i+1<n → b i ≤ b (i+1))
    (hs : ∀ k≤n, ∑ i ∈ range k, (a i)^2 ≤ ∑ i ∈ range k,(b i)^2) :
    ∑ i ∈ range n,(a i)^2/b i ≤ ∑ i ∈ range n,b i := by
  let D := fun k => (∑ i ∈ range k,(b i)^2)-(∑ i ∈ range k,(a i)^2)
  let E := fun k => (∑ i ∈ range k,b i)-(∑ i ∈ range k,(a i)^2/b i)
  have h (k : ℕ) (hk : k≤n) : D k / b (k-1) ≤ E k := by
    induction k with
    | zero => simp [D,E]
    | succ k ih =>
      have j := hb k hk
      have hy : D k/b k ≤ D k/b (k-1) := by
        by_cases h : k=0
        · simp [h]
        apply div_le_div_of_nonneg_left (sub_nonneg.mpr (hs k (by omega))) (hb _ (by omega))
        simpa [Nat.sub_add_cancel (show 1≤k by omega)] using hd (k-1) (by omega)
      have hg := hy.trans (ih (by omega))
      change D (k+1)/b k ≤ E (k+1)
      unfold D E at *
      rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
        show ((∑ i ∈ range k,(b i)^2)+b k^2-((∑ i ∈ range k,(a i)^2)+a k^2))/b k =
          ((∑ i ∈ range k,(b i)^2)-(∑ i ∈ range k,(a i)^2))/b k+b k-a k^2/b k by field_simp; ring]
      linarith only [hg]
  by_cases hk : n=0
  · simp [hk]
  exact sub_nonneg.mp ((div_nonneg (sub_nonneg.mpr (hs n le_rfl)) (hb (n-1) (by omega)).le).trans (h n le_rfl))

end VolOneA

#print axioms VolOneA.nonneg671
#print axioms VolOneA.q67_note
#print axioms VolOneA.nonneg681
#print axioms VolOneA.q68_note1
#print axioms VolOneA.nonneg682
#print axioms VolOneA.q68_note2
#print axioms VolOneA.ex516_note
