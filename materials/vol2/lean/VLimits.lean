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
theorem ex1311best (k : ℝ) (h : ∀ a b c : ℝ, 0<a → 0<b → 0<c →
    k/3+3/2 ≤ a/(b+c)+b/(c+a)+c/(a+b)+k*(a*b+b*c+c*a)/(a+b+c)^2) : k ≤ 6 := by
  by_contra! e
  obtain ⟨t, ht, hu⟩ := exists_between (lt_min (show (0:ℝ)<1 by norm_num) (show 0<(k-6)/4 by linarith))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hu
  have u := h t 1 1 ht one_pos one_pos
  rw [add_comm (1:ℝ) t, add_assoc (t/(1+1)) (1/(t+1)) (1/(t+1)), ← add_div] at u
  field_simp at u
  replace u := (div_le_div_iff₀ (by positivity) (by positivity)).mp u
  have l : 2*k*(t+1) ≤ 3*(t+2)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (1-t)^2 by exact pow_pos (by linarith) _)
    linarith only [u]
  nlinarith [mul_pos (sub_pos.mpr e) ht]
theorem q13best (k : ℝ) (h : ∀ a b c : ℝ, 0<a → 0<b → 0<c →
    1+k/3 ≤ 8*(a*b*c)/((a+b)*(b+c)*(c+a))+k*(a^2+b^2+c^2)/(a+b+c)^2) : 6 ≤ k := by
  by_contra! e
  obtain ⟨t, ht, hu⟩ := exists_between (lt_min (show (0:ℝ)<1 by norm_num) (show 0<(6-k)/20 by linarith))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hu
  have u := h t 1 1 ht one_pos one_pos
  rw [add_comm (1:ℝ) t] at u
  field_simp at u
  replace u := (div_le_div_iff₀ (by positivity) (by positivity)).mp u
  have l : 3*(t+2)^2 ≤ 2*k*(t+1)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (1-t)^2 by exact pow_pos (by linarith) _)
    linarith only [u]
  nlinarith [mul_nonneg (sub_nonneg.mpr e.le) (show 0 ≤ t^2+2*t by positivity)]
end Rev

#print axioms Rev.ex1311best
#print axioms Rev.q13best
