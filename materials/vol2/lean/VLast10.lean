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
namespace VLast10

private theorem combine (g : ℝ → ℝ) (D : ℝ) (_hD : 0 ≤ D)
    (lo : ∀ x : ℝ, 0 < x → x ≤ 1/18 → g x ≤ -D)
    (mid : ∀ x : ℝ, 0 < x → x ≤ 4/9 → g x ≤ 0)
    (hi : ∀ x : ℝ, 0 < x → x ≤ 1/2 → g x ≤ D)
    (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (ha' : a ≤ 1/2) (hb' : b ≤ 1/2) (hc' : c ≤ 1/2) (hd' : d ≤ 1/2)
    (hs : a+b+c+d=1) : g a+g b+g c+g d ≤ D := by
  have pair (x y : ℝ) (hx : 0<x) (hy : 0<y) (h : x+y ≤ 1/2) : g x+g y ≤ 0 := by
    by_cases h1 : x ≤ 4/9
    · by_cases h2 : y ≤ 4/9
      · linarith only [mid x hx h1,mid y hy h2]
      · linarith only [lo x hx (by linarith),hi y hy (by linarith)]
    · linarith only [hi x hx (by linarith),lo y hy (by linarith)]
  have aux (x y z t : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) (ht : 0<t)
      (hx' : x ≤ 1/2) (hy' : y ≤ 1/2) (h : z+t ≤ 1/2) (he : x+y+z+t=1) :
      g x+g y+g z+g t ≤ D := by
    by_cases h1 : x ≤ 4/9
    · linarith only [mid x hx h1,hi y hy hy', pair z t hz ht h]
    by_cases h2 : y ≤ 4/9
    · linarith only [hi x hx hx',mid y hy h2, pair z t hz ht h]
    by_cases h3 : z ≤ 1/18
    · linarith only [hi x hx hx',hi y hy hy',lo z hz h3,mid t ht (by linarith)]
    · linarith only [hi x hx hx',hi y hy hy',mid z hz (by linarith),lo t ht (by linarith)]
  by_cases he : c+d ≤ 1/2
  · exact aux a b c d ha hb hc hd ha' hb' he hs
  · linarith only [aux c d a b hc hd ha hb hc' hd' (by linarith) (by linarith)]

private theorem normalized (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (ha' : a ≤ 1/2) (hb' : b ≤ 1/2) (hc' : c ≤ 1/2) (hd' : d ≤ 1/2)
    (hs : a+b+c+d=1) :
    √(a/(1-a))+√(b/(1-b))+√(c/(1-c))+√(d/(1-d)) ≤ 1+3/√5 := by
  let g := fun x : ℝ => 5*√5*√(x/(1-x))-(2+18*x)
  let D := 5*√5-11
  have hsq := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
  have hD : 0≤D := by dsimp [D]; nlinarith [Real.sqrt_nonneg 5]
  have hU : D ≤ 1/5 := by dsimp [D]; nlinarith
  have bound (x y : ℝ) (hx : 0<x) (hx' : x<1) (hy : 0≤y)
      (ht : 0 ≤ y^2*(1-x)-125*x) : g x ≤ y-(2+18*x) := by
    dsimp [g]
    refine sub_le_sub ?_ le_rfl
    apply le_of_sq_le_sq _ hy
    rw [mul_pow,mul_pow,hsq, Real.sq_sqrt (div_pos hx (sub_pos.mpr hx')).le,
      ← mul_div_assoc,div_le_iff₀ (sub_pos.mpr hx')]
    linarith only [ht]
  have low (x : ℝ) (hx : 0<x) (he : x ≤ 1/18) : g x ≤ -D := by
    have ht : 0 ≤ (9/5+18*x)^2*(1-x)-125*x := by
      have h : 0 ≤ 1/18-x := sub_nonneg.mpr he
      linarith only [h,sq_nonneg (1/18-x),pow_nonneg h 3]
    apply (bound x (9/5+18*x) hx (by linarith) (by positivity) ht).trans
    rw [show 9/5+18*x-(2+18*x) = -(1/5) by ring]
    exact neg_le_neg hU
  have mid (x : ℝ) (hx : 0<x) (he : x ≤ 4/9) : g x ≤ 0 := by
    have ht : 0 ≤ (2+18*x)^2*(1-x)-125*x := by
      linarith only [mul_nonneg (sq_nonneg (6*x-1)) (show 0≤4-9*x by linarith)]
    linarith only [bound x (2+18*x) hx (by linarith) (by positivity) ht]
  have high (x : ℝ) (hx : 0<x) (he : x ≤ 1/2) : g x ≤ D := by
    by_cases hl : x ≤ 4/9
    · exact (mid x hx hl).trans hD
    have hq : 0 ≤ 162*x^2+(-243+90*√5)*x-90*√5+206 := by
      dsimp [D] at hD hU
      linarith only [hU, mul_nonneg hx.le hD, mul_nonneg hx.le (show 0 ≤ 162*x-45 by linarith)]
    have ht : 0 ≤ (2+18*x+D)^2*(1-x)-125*x := by
      dsimp [D]
      linarith only [mul_nonneg (show 0 ≤ 1-2*x by linarith) hq,
        congrArg (fun w : ℝ => 25*(1-x)*w) hsq]
    linarith only [bound x (2+18*x+D) hx (by linarith) (by positivity) ht]
  have hu := combine g D hD low mid high a b c d ha hb hc hd ha' hb' hc' hd' hs
  dsimp [g,D] at hu
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<5*√5 by positivity)
  rw [mul_add (5*√5) 1,show 5*√5*(3/√5)=15 by field_simp; ring]
  linarith only [hu,hs]

theorem ex338 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (ha' : a ≤ b+c+d) (hb' : b ≤ c+d+a) (hc' : c ≤ d+a+b) (hd' : d ≤ a+b+c) :
    √(a/(b+c+d))+√(b/(c+d+a))+√(c/(d+a+b))+√(d/(a+b+c)) ≤ 1+3/√5 := by
  let S := a+b+c+d
  have hs : 0<S := by dsimp [S]; positivity
  have half (x : ℝ) (h : 2*x≤S) : x/S ≤ 1/2 := by
    rw [div_le_div_iff₀ hs (by norm_num)]
    linarith
  have n := normalized (a/S) (b/S) (c/S) (d/S) (by positivity) (by positivity)
    (by positivity) (by positivity) (half _ (by dsimp [S];linarith)) (half _ (by dsimp [S];linarith))
    (half _ (by dsimp [S];linarith)) (half _ (by dsimp [S];linarith))
    (by rw [← add_div,← add_div,← add_div]; exact div_self hs.ne')
  have he (x y : ℝ) (hy : 0<y) (h : x+y=S) : (x/S)/(1-x/S)=x/y := by
    rw [show 1-x/S=y/S by field_simp; linarith]
    field_simp
  rwa [he a (b+c+d) (by positivity) (by dsimp [S]; ring),
    he b (c+d+a) (by positivity) (by dsimp [S]; ring),
    he c (d+a+b) (by positivity) (by dsimp [S]; ring),
    he d (a+b+c) (by positivity) (by dsimp [S]; ring)] at n

end VLast10

#print axioms VLast10.ex338
