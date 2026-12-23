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
theorem ex539 (k : ℝ) :
    (∀ a b c : ℝ, 3≤a*b+b*c+c*a → (k+1)^3 ≤ (a^2+k)*(b^2+k)*(c^2+k)) ↔ 1/3 ≤ k := by
  constructor
  · intro h
    by_contra! neg
    by_cases hn : k<0
    · let t := 2-k
      have v := h t t 0 (by dsimp [t]; nlinarith [sq_nonneg k])
      have g : 0 < (t^2+k)^2 - (k+1)^2 := by
        have p : 0<t^2-1 := by dsimp [t]; nlinarith [sq_nonneg k]
        have q : 0<t^2+2*k+1 := by dsimp [t]; nlinarith [sq_nonneg k]
        linarith only [mul_pos p q]
      linarith only [v,mul_neg_of_neg_of_pos hn g,sq_nonneg (k+1)]
    have hk : 0<k+1 := by linarith
    let p := 4*k/(k+1)
    have hp : p<1 := (div_lt_iff₀ hk).mpr (by linarith)
    let u := (3-p)/2
    have hu : 1<u := by dsimp [u]; linarith
    let r := √(u^2-p)
    have hr : r^2=u^2-p := Real.sq_sqrt (by nlinarith)
    have eq : 1*(u+r)+(u+r)*(u-r)+(u-r)*1=3 := by
      have a : 2*u=3-p := by dsimp [u]; ring
      linarith
    have eq2 : k*(1+(u+r)+(u-r))-1*(u+r)*(u-r)=0 := by
      have p1 : p*(k+1)=4*k := div_mul_cancel₀ _ hk.ne'
      have a : 2*u=3-p := by dsimp [u]; ring
      linarith only [congrArg (fun x : ℝ => x*k) a, p1,hr,eq, (show 2*u*k=(3-p)*k by rw [a])]
    have v := h 1 (u+r) (u-r) eq.ge
    have id (a b c : ℝ) : (a^2+k)*(b^2+k)*(c^2+k) =
        (k*(a+b+c)-a*b*c)^2+k*(a*b+b*c+c*a-k)^2 := by ring
    rw [id,eq,eq2] at v
    linarith only [v,sq_pos_of_ne_zero (show 3*k-1≠0 by linarith)]
  · intro hk a b c h
    have t : 3 ≤ a^2+b^2+c^2 := by nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
    have u : 3 ≤ a^2*b^2+b^2*c^2+c^2*a^2 := by
      have e : 9 ≤ (a*b+b*c+c*a)^2 := by nlinarith
      linarith only [e,sq_nonneg (a*b-b*c),sq_nonneg (b*c-c*a),sq_nonneg (c*a-a*b)]
    have g : 0≤k-1/3 := by linarith
    have v := mul_nonneg g (sub_nonneg.mpr u)
    have w := mul_nonneg (mul_nonneg g (show 0≤k+1/3 by linarith)) (sub_nonneg.mpr t)
    have d := mul_nonneg (sub_nonneg.mpr h) (show 0≤a*b+b*c+c*a+7/3 by linarith)
    linarith only [v,w,d,sq_nonneg ((a+b+c)/3-a*b*c)]
end Rev

#print axioms Rev.ex539
