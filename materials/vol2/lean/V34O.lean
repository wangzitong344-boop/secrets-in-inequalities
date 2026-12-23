import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 1200
namespace V34
theorem prac31counter :
    let a := (19:ℝ)/16
    let b := (22:ℝ)/16
    let c := (24:ℝ)/16
    let d := (0:ℝ)
    0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d ∧ a^2+b^2+c^2+d^2+a*b*c+b*c*d+c*d*a+d*a*b=8 ∧ 4<a+b+c+d := by
  norm_num

theorem prac31 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (h : a^3+b^3+c^3+d^3+a*b*c+b*c*d+c*d*a+d*a*b=8) : a+b+c+d ≤ 4 := by
  let m := (a+b+c+d)/4
  have hm : 0≤m := by dsimp [m]; positivity
  have aux (x : ℝ) (hx : 0≤x) : 0≤(4*x+2*m)*(x-m)^2 := by positivity
  have g : m^3≤1 := by
    have p := aux a ha
    have q := aux b hb
    have r := aux c hc
    have s := aux d hd
    dsimp [m] at p q r s ⊢
    linarith only [p,q,r,s,h]
  have z : m ≤ 1 := by
    by_contra! e
    nlinarith [mul_pos (show 0<m-1 by linarith) (show 0<m^2+m+1 by positivity)]
  dsimp [m] at z
  linarith

theorem ex421equal :
    let a := (2:ℝ)/3
    let b := (2:ℝ)
    a+a+a+b=4 ∧ a≠b ∧ 3/a+1/b-4=3/4*(3*a^2+b^2-4) := by
  norm_num

theorem ex439counter :
    2/((1:ℝ)+4)+1/(1+1/4^2)<3/2 := by norm_num

theorem prac44counter :
    let x := (3:ℝ)/2
    let y := (0:ℝ)
    let r := (x+y)/2
    x*y<1 ∧ 1/(2+Real.sqrt 2+1)≤r ∧ Real.sqrt x/(1-x)+Real.sqrt y/(1-y)<2*Real.sqrt r/(1-r) := by
  dsimp
  refine ⟨by norm_num,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith [Real.sqrt_nonneg 2]
  · rw [Real.sqrt_zero,zero_div,add_zero]
    exact lt_trans (div_neg_of_pos_of_neg (by positivity) (by norm_num)) (div_pos (by positivity) (by norm_num))

end V34

#print axioms V34.prac31counter
#print axioms V34.prac31
#print axioms V34.ex421equal
#print axioms V34.ex439counter
#print axioms V34.prac44counter
