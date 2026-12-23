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
namespace V2B
theorem ex244 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : c ≤ b) :
    2*(a-b)*(b-c)^2 ≤ a^2*(a-b)+b^2*(b-c)+c^2*(c-a) := by
  rcases le_total a b with l | l
  · have t : 2*(a-b)*(b-c)^2 ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    linarith only [t, mul_nonneg (show 0 ≤ 2*a+b by positivity) (sq_nonneg (a-b)),
      mul_nonneg (show 0 ≤ 2*b+c by positivity) (sq_nonneg (b-c)),
      mul_nonneg (show 0 ≤ 2*c+a by positivity) (sq_nonneg (c-a))]
  have hx := sub_nonneg.mpr l
  have hy := sub_nonneg.mpr h
  have g : 0 ≤ c*((a-b)^2+(b-c)^2+(a-c)^2) := by positivity
  rcases le_total (a-b) (b-c) with q | q
  · linarith only [g, mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ a+b-2*c by linarith),
      mul_nonneg (sq_nonneg (b-c)) (sub_nonneg.mpr q)]
  · linarith only [g, mul_nonneg (mul_nonneg (show 0 ≤ a-c by linarith)
      (show 0 ≤ a+b-2*c by linarith)) (sub_nonneg.mpr q), pow_nonneg hy 3]

theorem ex244_false :
    ¬(∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
       2*(a-b)*(b-c)^2 ≤ a^2*(a-b)+b^2*(b-c)+c^2*(c-a)) := by
  intro H
  have k := H 1 0 1 (by norm_num) le_rfl (by norm_num)
  norm_num at k

theorem ex2513a (a b c : ℝ) :
    3*(a^3*b+b^3*c+c^3*a) ≤ (a^2+b^2+c^2)^2 := by
  by_cases h : a = c ∧ b = c
  · rw [h.1,h.2]; exact le_of_eq (by ring)
  have hp : 0 < (a-c)^2+(b-c)^2+(a-b)^2 := by
    by_contra! k
    apply h
    constructor <;> nlinarith [sq_nonneg (a-c),sq_nonneg (b-c),sq_nonneg (a-b)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*((a-c)^2+(b-c)^2+(a-b)^2) by positivity)
  set x := a-c with hx
  set y := b-c with hy
  have E : a = x+c := by linarith
  have F : b = y+c := by linarith
  rw [E,F]
  linarith only [sq_nonneg (x^3+4*x*y^2-5*x^2*y+y^3+c*(x^2+y^2+(x-y)^2)),
    sq_nonneg (y^3-2*x*y^2-x^2*y+x^3)]

theorem ex2513b (a b c : ℝ) :
    2*(a^3*b+b^3*c+c^3*a) ≤ a^4+b^4+c^4+a*b^3+b*c^3+c*a^3 := by
  by_cases h : a = c ∧ b = c
  · rw [h.1,h.2]; exact le_of_eq (by ring)
  have hp : 0 < (a-c)^2+(b-c)^2+(a-b)^2 := by
    by_contra! k
    apply h
    constructor <;> nlinarith [sq_nonneg (a-c),sq_nonneg (b-c),sq_nonneg (a-b)]
  apply le_of_mul_le_mul_left _ (show 0 < 6*((a-c)^2+(b-c)^2+(a-b)^2) by positivity)
  set x := a-c with hx
  set y := b-c with hy
  have E : a = x+c := by linarith
  have F : b = y+c := by linarith
  rw [E,F]
  linarith only [sq_nonneg (3*x^3+3*y^3-6*x^2*y+3*x*y^2+3*c*(x^2+y^2+(x-y)^2)),
    sq_nonneg (y^3-3*x*y^2+x^3)]

theorem ex254b_false :
    ¬(∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a+b+c+d=4 →
    a^3*b+b^3*c+c^3*d+d^3*a+23*a*b*c*d ≤ 4) := by
  intro H
  have k := H 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at k

theorem ex255_false :
    ¬(∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a+b+c+d=3 →
    a*b*(b+c)+b*c*(c+d)+c*a*(d+a)+d*a*(a+b) ≤ 4) := by
  intro H
  have k := H (6/5) (7/10) (9/10) (1/5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at k

theorem q9_false :
    ¬(∀ a b c : ℝ, 0<a → 0<b → 0<c → a*b*c=1 → (a+b+c-3)*(6-a*b-b*c-c*a) ≤ 1) := by
  intro H
  have k := H 4 (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at k
end V2B

#print axioms V2B.ex244
#print axioms V2B.ex244_false
#print axioms V2B.ex2513a
#print axioms V2B.ex2513b
#print axioms V2B.ex254b_false
#print axioms V2B.ex255_false
#print axioms V2B.q9_false
