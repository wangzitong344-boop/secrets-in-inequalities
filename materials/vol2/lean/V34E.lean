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
private lemma cubicAMGM (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    27*x*y*z ≤ (x+y+z)^3 := by
  nlinarith only [mul_nonneg (sq_nonneg (x-y)) hz,
    mul_nonneg (sq_nonneg (x+y-2*z)) (show 0≤4*(x+y)+z by positivity)]

private lemma schur3 (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    4*(x+y+z)*(x*y+y*z+z*x) ≤ (x+y+z)^3+9*x*y*z := by
  have aux (a b c : ℝ) (h : 0 ≤ c) (p : c ≤ a) (q : c ≤ b) :
      4*(a+b+c)*(a*b+b*c+c*a) ≤ (a+b+c)^3+9*a*b*c := by
    nlinarith only [mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ a+b-c by linarith),
      mul_nonneg h (mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr q))]
  rcases le_total z x with p|p
  · rcases le_total z y with q|q
    · exact aux x y z hz p q
    · linarith only [aux z x y hy q (q.trans p)]
  · rcases le_total x y with q|q
    · linarith only [aux y z x hx q p]
    · linarith only [aux z x y hy (q.trans p) q]

private lemma rev336 (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (h : 3*(x^2*y^2+y^2*z^2+z^2*x^2)+7*x^2*y^2*z^2=16) : 3 ≤ x+y+z := by
  let s := x+y+z
  let p := x*y+y*z+z*x
  let q := x*y*z
  have hs : 0≤s := by dsimp [s]; positivity
  have hp : 0≤p := by dsimp [p]; positivity
  have hq : 0≤q := by dsimp [q]; positivity
  have hm : 3*p ≤ s^2 := by
    dsimp [p,s]
    nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
  have hc : 27*q ≤ s^3 := by
    dsimp [q,s]; linarith only [cubicAMGM x y z hx hy hz]
  have hd : 4*s*p ≤ s^3+9*q := by
    dsimp [p,s,q]; linarith only [schur3 x y z hx hy hz]
  have he : 3*p^2-6*s*q+7*q^2=16 := by dsimp [p,s,q]; linarith only [h]
  by_contra! H
  change s<3 at H
  have e : s^2<9 := by nlinarith
  have j : 3*q ≤ s := by nlinarith only [hc,mul_le_mul_of_nonneg_left e.le hs]
  have u : 48 ≤ 9*p^2-11*s*q := by nlinarith only [he,mul_le_mul_of_nonneg_left j hq]
  have l : 4*p-9 ≤ s*q := by
    nlinarith only [mul_le_mul_of_nonneg_left hd hs,mul_nonneg (show 0 ≤ 9-s^2 by linarith) (show 0 ≤ 9+s^2-4*p by linarith)]
  have r : 2 ≤ p := by nlinarith [mul_nonneg hs hq]
  nlinarith [mul_pos (show 0<3-p by linarith) (show 0<9*p-17 by linarith)]

theorem ex336 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    3/2 ≤ Real.sqrt (a/(b+3*c))+Real.sqrt (b/(c+3*a))+Real.sqrt (c/(a+3*b)) := by
  have d := rev336 (2*Real.sqrt (a/(b+3*c))) (2*Real.sqrt (b/(c+3*a))) (2*Real.sqrt (c/(a+3*b)))
    (by positivity) (by positivity) (by positivity)
  have L : 3 ≤ 2*Real.sqrt (a/(b+3*c))+2*Real.sqrt (b/(c+3*a))+2*Real.sqrt (c/(a+3*b)) := by
    apply d
    simp only [mul_pow, Real.sq_sqrt (show 0≤a/(b+3*c) by positivity),Real.sq_sqrt (show 0≤b/(c+3*a) by positivity),Real.sq_sqrt (show 0≤c/(a+3*b) by positivity)]
    have d1 : 0 < b+3*c := by positivity
    have d2 : 0 < c+3*a := by positivity
    have d3 : 0 < a+3*b := by positivity
    field_simp
    ring
  linarith

theorem prac33 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : 3*(a+b+c)+28=a*b*c) :
    3/2 ≤ 1/Real.sqrt a+1/Real.sqrt b+1/Real.sqrt c := by
  have L : 3 ≤ 2/Real.sqrt a+2/Real.sqrt b+2/Real.sqrt c := by
    apply rev336 _ _ _ (by positivity) (by positivity) (by positivity)
    simp only [div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, Real.sq_sqrt hc.le]
    field_simp
    linear_combination 16*(a*b*c)^2*h
  simp only [div_eq_mul_inv] at L ⊢
  linarith

end V34

#print axioms V34.ex336
#print axioms V34.prac33
