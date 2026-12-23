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
namespace V7A

theorem prop721 (a b : ℝ) : a ≥ b ∨ a ≤ b := le_total b a

theorem prop722 (a b c : ℝ) (h : b ≥ c) : b ≥ a ∨ a ≥ c := by
  exact (le_total a b).imp_right (le_trans h)

theorem prop722_counterexample : (2:ℝ) ≥ 1 ∧ ¬ ((2:ℝ) ≥ 3 ∨ (3:ℝ) ≤ 1) := by norm_num

theorem thm12_counterexample :
    let F := fun x y : ℝ => 1+x*y-(x+y)
    F 1 0 = 0 ∧ F 1 1 = 0 ∧ F 2 0 < 0 ∧ (2:ℝ)+0=2 := by norm_num

theorem ex741_original :
    let a : ℝ := 1
    let b : ℝ := 0
    let c : ℝ := 0
    a^3+b^3+c^3+a*b+b*c+c*a+1 <
    2*(a^2+b^2+c^2)+(1-4*√6/9)*(a+b-c)*(b+c-a)*(c+a-b)+4*√6/9*a*b*c := by
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  have hp := Real.sqrt_nonneg 6
  dsimp
  nlinarith

theorem ex762_1 (a b c : ℝ) :
    a^4+b^4+c^4-a*b*c*(a+b+c) =
    ((a+b)^2+c^2)*(a-b)^2+((a+c)*(b+c)+a*b)*(c-a)*(c-b) := by ring

theorem ex762_2 (a b c : ℝ) :
    a^3*b+b^3*c+c^3*a-a*b*c*(a+b+c) =
    c*(a+b)*(a-b)^2+(a^2+a*c)*(c-a)*(c-b) := by ring

theorem ex762_3 (a b c : ℝ) :
    (a+b)*(b+c)*(c+a)-8*a*b*c =
    2*c*(a-b)^2+(a+b)*(c-a)*(c-b) := by ring

theorem schur190 (a b c : ℝ) :
    a^2*b*(a-b)+b^2*c*(b-c)+c^2*a*(c-a) =
    a*b*(a-b)^2+(a*c+a*b-b^2)*(c-a)*(c-b) := by ring

theorem schur192 (a b c A B C : ℝ) :
    A*(b-c)^2+B*(c-a)^2+C*(a-b)^2 =
    (A+B)*(c-a)*(c-b)+(B+C)*(a-b)*(a-c)+(C+A)*(b-a)*(b-c) := by ring

theorem ex731_n2 (a b : ℝ) (h : a+b=2) : a^2+b^2+2*a*b=4 := by
  nlinarith [congrArg (fun t : ℝ => t^2) h]

theorem ex735_lemma (v w k V W : ℝ) (h : v+w=1) :
    (-V+W)*v*w + (1-v*V-w*W)*(v-w) =
    v^2*(1-V)-w^2*(1-W) := by
  linear_combination (w-v)*h

theorem ex736_missing : (1:ℝ)*0+0*0+0*0+0*1+1*0+0*0 =
    24*(1^2*0^2*0^2+0^2*0^2*0^2+0^2*0^2*1^2+0^2*1^2*0^2) := by norm_num

end V7A

#print axioms V7A.prop721
#print axioms V7A.prop722
#print axioms V7A.prop722_counterexample
#print axioms V7A.thm12_counterexample
#print axioms V7A.ex741_original
#print axioms V7A.ex762_1
#print axioms V7A.ex762_2
#print axioms V7A.ex762_3
#print axioms V7A.schur190
#print axioms V7A.schur192
#print axioms V7A.ex731_n2
#print axioms V7A.ex735_lemma
#print axioms V7A.ex736_missing
