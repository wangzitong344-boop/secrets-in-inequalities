import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace Rev
private def F (k a b c : ℝ) :=
    (2*(a*(a+b)*(a+c)+b*(b+c)*(a+b)+c*(c+a)*(c+b))-3*(a+b)*(a+c)*(b+c))*(a^2+b^2+c^2)
    -2*k*(a^2+b^2+c^2-a*b-b*c-c*a)*(a+b)*(a+c)*(b+c)
private theorem mid (k r v c : ℝ) (hr : 0≤r) (hv : 0≤v) (hc : 0≤c) (hk : 0≤k)
    (hu : k ≤ 3/4) (he : k^2=2-2*k) :
    0 ≤ F k (c+v+r+r) (c+v) c := by
  have e0 : 0 ≤ F 0 (c+v+r+r) (c+v) c - F 0 (c+v+r) (c+v+r) c := by
    unfold F; ring_nf; positivity
  have e1 : 0 ≤ F (3/4) (c+v+r+r) (c+v) c - F (3/4) (c+v+r) (c+v+r) c := by
    unfold F; ring_nf; positivity
  have ep : F k (c+v+r) (c+v+r) c =
      2*(v+r)^2*(c+(c+v+r))*(c-k*(c+v+r))^2 := by
    unfold F
    linear_combination -2*(v+r)^2*(c+(c+v+r))*(c+v+r)^2 * he
  have ed : 0 ≤ F k (c+v+r+r) (c+v) c - F k (c+v+r) (c+v+r) c := by
    have e := add_nonneg (mul_nonneg (sub_nonneg.mpr hu) e0) (mul_nonneg hk e1)
    unfold F at *
    linarith only [e]
  rw [ep] at ed
  exact le_trans (by positivity) (sub_nonneg.mp ed)
private theorem sortedF (a b c k : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hk : 0≤k) (hu : k ≤ 3/4) (he : k^2=2-2*k) : 0 ≤ F k a b c := by
  have g (x y z : ℝ) (hz : 0<z) (hx : z≤x) (hy : z≤y) : 0 ≤ F k x y z := by
    rcases le_total y x with h|h
    · have l := mid k ((x-y)/2) (y-z) z (by linarith) (by linarith) hz.le hk hu he
      rw [show z+(y-z)+(x-y)/2+(x-y)/2=x by ring, show z+(y-z)=y by ring] at l
      exact l
    · have l := mid k ((y-x)/2) (x-z) z (by linarith) (by linarith) hz.le hk hu he
      rw [show z+(x-z)+(y-x)/2+(y-x)/2=y by ring, show z+(x-z)=x by ring] at l
      rw [show F k x y z=F k y x z by unfold F; ring]
      exact l
  rcases le_total c a with h|h
  · rcases le_total c b with j|j
    · exact g a b c hc h j
    rw [show F k a b c=F k c a b by unfold F; ring]
    exact g c a b hb j (j.trans h)
  rcases le_total a b with j|j
  · rw [show F k a b c=F k b c a by unfold F; ring]
    exact g b c a ha j h
  rw [show F k a b c=F k c a b by unfold F; ring]
  exact g c a b hb (j.trans h) j
theorem ex1310 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    √3-1+3/2 ≤ a/(b+c)+b/(c+a)+c/(a+b)+(√3-1)*(a*b+b*c+c*a)/(a^2+b^2+c^2) := by
  have q := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have z := Real.sqrt_nonneg 3
  have v := sortedF a b c (√3-1) ha hb hc (by nlinarith) (by nlinarith) (by nlinarith)
  unfold F at v
  rw [add_comm c a]
  field_simp
  first | apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr | skip
  linarith only [v]
theorem ex1310best (k : ℝ) (h : ∀ a b c : ℝ, 0<a → 0<b → 0<c →
    k+3/2 ≤ a/(b+c)+b/(c+a)+c/(a+b)+k*(a*b+b*c+c*a)/(a^2+b^2+c^2)) :
    k ≤ √3-1 := by
  have q := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have z := Real.sqrt_nonneg 3
  have g (t : ℝ) (ht : 0<t) (hu : t<1) : 2*k*(t+1) ≤ t^2+2 := by
    have u := h t 1 1 ht one_pos one_pos
    rw [add_comm (1:ℝ) t, add_assoc (t/(1+1)) (1/(t+1)) (1/(t+1)), ← add_div] at u
    field_simp at u
    replace u := (div_le_div_iff₀ (by positivity) (by positivity)).mp u
    apply le_of_mul_le_mul_left _ (show 0 < (1-t)^2 by exact pow_pos (by linarith) _)
    linarith only [u]
  have i := g (√3-1) (by nlinarith) (by nlinarith)
  apply le_of_mul_le_mul_left _ (show 0 < √(3:ℝ) by positivity)
  nlinarith
end Rev

#print axioms Rev.ex1310
#print axioms Rev.ex1310best
