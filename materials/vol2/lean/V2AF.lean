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
namespace V2AF
private noncomputable def F (x : ℝ) :=
  (16-752*√3/81)*x^4+(-32+496*√3/27)*x^3+(24-368*√3/27)*x^2+(-8+328*√3/81)*x+1
private theorem bound : 17320508/10000000 ≤ √3 ∧ √3 ≤ 17320509/10000000 := by
  have h := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have k := sqrt_nonneg 3
  constructor <;> nlinarith
private theorem bd (x : ℝ) (hx : 0≤x) (h : x≤1) : √((1-x)/(1+x)) ≤ F x := by
  obtain ⟨l,u⟩ := bound
  have f : 0≤F x := by
    have p : 0≤328*√3/81-7 := by linarith
    have q : 0≤24-368*√3/27-32+496*√3/27+16-752*√3/81 := by linarith
    have m : 0≤32-496*√3/27 := by linarith
    have n : 0≤752*√3/81-16 := by linarith
    have t : 0≤1-x^2 := by nlinarith
    unfold F
    linarith only [h,mul_nonneg p hx,mul_nonneg q (sq_nonneg x),
      mul_nonneg m (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h)),mul_nonneg n (mul_nonneg (sq_nonneg x) t)]
  apply le_of_sq_le_sq _ f
  rw [sq_sqrt (div_nonneg (sub_nonneg.mpr h) (by positivity)),div_le_iff₀ (by positivity)]
  have p : 0≤1125376/2187-24064*√3/81 := by linarith
  have q : 0≤23552*√3/81-122368/243 := by linarith
  have r : 0≤4096*√3/27-191488/729 := by linarith
  have s : 0≤1161472/2187-24832*√3/81 := by linarith
  have t : 0≤10496*√3/81-224 := by linarith
  have m : 0≤x*(x-1/2)^4*((1125376/2187-24064*√3/81)*x^4+(23552*√3/81-122368/243)*x^3+
      (4096*√3/27-191488/729)*x^2+(1161472/2187-24832*√3/81)*x+(10496*√3/81-224)) := by positivity
  have v := congrArg (fun t : ℝ => t*(64*x^2*(x+1)*(94*x^3-186*x^2+138*x-41)^2/6561))
    (Real.sq_sqrt (show (0:ℝ)≤3 by norm_num))
  unfold F
  linear_combination m - v
theorem q18 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a+b+c=1) :
    √((1-a)/(1+a))+√((1-b)/(1+b))+√((1-c)/(1+c)) ≤ (2*√3+3)/3 := by
  have j : F a+F b+F c ≤ (2*√3+3)/3 := by
    obtain ⟨l,u⟩ := bound
    have m : 0≤ -2+94*√3/81 := by linarith
    have n : 0≤32-1456*√3/81 := by linarith
    have e : (2*√3+3)/3 - (F a+F b+F c) =
        (-2+94*√3/81)*(1-4*(a*b+b*c+c*a))^2+(32-1456*√3/81)*a*b*c := by
      unfold F
      rw [show c=1-a-b by linarith]
      ring
    apply sub_nonneg.mp
    rw [e]
    positivity
  exact le_trans (add_le_add (add_le_add (bd a ha (by linarith)) (bd b hb (by linarith))) (bd c hc (by linarith))) j
end V2AF

#print axioms V2AF.q18
