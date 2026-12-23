import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace V34
private theorem rev335 (x y z : ℝ) (hx : 1≤x) (hy : 1≤y) (hz : 1≤z)
    (p : x+y+z=15) (h : z≤x) (g : z≤y) :
    1/24 ≤ 1/(x^2+47)+1/(y^2+47)+1/(z^2+47) := by
  let t := (x+y)/2
  have tl : 5≤t := by dsimp [t];linarith
  have tu : t≤7 := by dsimp [t];linarith
  have he : 1/24 ≤ 2/(t^2+47)+1/(z^2+47) := by
    rw [show z=15-2*t by dsimp [t];linarith]
    rw [div_add_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (mul_nonneg (show 0≤t+2 by linarith) (show 0≤7-t by linarith)) (sq_nonneg (t-5))]
  have step : 2/(t^2+47) ≤ 1/(x^2+47)+1/(y^2+47) := by
    rw [div_add_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
    dsimp [t]
    have e : 0≤x^2+4*x*y+y^2-94 := by nlinarith [show 10 ≤ x+y by linarith]
    linarith only [mul_nonneg (sq_nonneg (x-y)) e]
  exact he.trans (add_le_add step le_rfl)

theorem ex335 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (u : 0<a+b) (v : 0<b+c) (w : 0<c+a) :
    15 ≤ Real.sqrt (1+48*a/(b+c))+Real.sqrt (1+48*b/(c+a))+Real.sqrt (1+48*c/(a+b)) := by
  let X := fun a b c : ℝ => Real.sqrt (1+48*a/(b+c))
  have S (a b c : ℝ) (ha : 0≤a) (hp : 0<b+c) :
      1 ≤ X a b c ∧ 1/((X a b c)^2+47)=(b+c)/(48*(a+b+c)) := by
    have h0 : 0 ≤ 48*a/(b+c) := div_nonneg (by positivity) hp.le
    have s : (X a b c)^2=1+48*a/(b+c) := Real.sq_sqrt (by linarith)
    constructor
    · nlinarith [show 0≤X a b c from Real.sqrt_nonneg _]
    · rw [s, div_eq_div_iff (by positivity) (by linarith)]
      field_simp
      <;> ring
  obtain ⟨X1,E1⟩ := S a b c ha v
  obtain ⟨X2,E2⟩ := S b c a hb w
  obtain ⟨X3,E3⟩ := S c a b hc u
  have aux (x y z : ℝ) (hx : 1≤x) (hy : 1≤y) (hz : 1≤z)
      (e : 1/(x^2+47)+1/(y^2+47)+1/(z^2+47)=1/24) (h : z≤x) (g : z≤y) : 15≤x+y+z := by
    by_contra! ht
    have j := rev335 (15-y-z) y z (by linarith) hy hz (by ring) (by linarith) g
    have l : 1/((15-y-z)^2+47)<1/(x^2+47) := one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    linarith
  let x := X a b c
  let y := X b c a
  let z := X c a b
  have e : 1/(x^2+47)+1/(y^2+47)+1/(z^2+47)=1/24 := by
    dsimp [x,y,z]
    rw [E1,E2,E3,show b+c+a=a+b+c by ring,show c+a+b=a+b+c by ring,← add_div,← add_div,div_eq_div_iff (by linarith) (by norm_num)]
    ring
  change 15 ≤ x+y+z
  rcases le_total z x with h|h
  · rcases le_total z y with g|g
    · exact aux x y z X1 X2 X3 e h g
    · linarith only [aux z x y X3 X1 X2 (by linarith only [e]) g (g.trans h)]
  · rcases le_total x y with g|g
    · linarith only [aux y z x X2 X3 X1 (by linarith only [e]) g h]
    · linarith only [aux z x y X3 X1 X2 (by linarith only [e]) (g.trans h) g]
end V34

#print axioms V34.ex335
