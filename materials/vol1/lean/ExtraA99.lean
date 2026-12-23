import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
open Finset
namespace VolOneA

namespace Note122
open Real
theorem basic (x y : ℝ) (hx : -0.9≤x) (h : x≤1) (hy : y^2≤1) :
    1+x/2-0.3*x^2+0.3*y^2 ≤ √(1+x+y^2) := by
  have he : 1+x/2-0.3*x^2≤√(1+x) := by
    apply le_sqrt_of_sq_le
    have hp : 0 ≤ 0.35+0.3*x-0.09*x^2 := by nlinarith
    nlinarith only [mul_nonneg (sq_nonneg x) hp]
  have hl := Real.sq_sqrt (by linarith : 0≤1+x)
  have hu : √(1+x)≤1.5 := by nlinarith
  refine le_trans (add_le_add he le_rfl) (le_sqrt_of_sq_le ?_)
  nlinarith only [hl,mul_le_mul_of_nonneg_right hu (sq_nonneg y),
    mul_le_mul_of_nonneg_left hy (sq_nonneg y),sq_nonneg y]

theorem s0 (x : ℝ) (hl : -1≤x) (hu : x≤1) :
    1.080+0.380*(x-0.41)+0.260*(x-0.41)^2 ≤ √(1+x^2) := by
  apply Real.le_sqrt_of_sq_le
  apply sub_nonneg.mp
  rcases le_total x (0.41) with h|h
  · have ha : 0≤x-(-1) := by linarith
    have hb : 0≤0.41-x := by linarith
    rw [show (1+x^2)-(1.080+0.380*(x-0.41)+0.260*(x-0.41)^2)^2 = (87405405676400*(0.41-x)^4*(x-(-1))^0+173310326960000*(0.41-x)^3*(x-(-1))^1+59808540000000*(0.41-x)^2*(x-(-1))^2+792800000000*(0.41-x)^1*(x-(-1))^3+170000000000*(0.41-x)^0*(x-(-1))^4) / (100000000000000*(1.41)^4) by ring]
    positivity
  · have ha : 0≤x-(0.41) := by linarith
    have hb : 0≤1-x := by linarith
    rw [show (1+x^2)-(1.080+0.380*(x-0.41)+0.260*(x-0.41)^2)^2 = (170000000000*(1-x)^4*(x-(0.41))^0+632800000000*(1-x)^3*(x-(0.41))^1+11112540000000*(1-x)^2*(x-(0.41))^2+16948390960000*(1-x)^1*(x-(0.41))^3+5479517356400*(1-x)^0*(x-(0.41))^4) / (100000000000000*(0.59)^4) by ring]
    positivity

theorem s1 (x : ℝ) (hl : -0.4≤x) (hu : x≤1) :
    1.187+0.421*(x-0.41)-0.115*(x-0.41)^2 ≤ √(1+x) := by
  apply Real.le_sqrt_of_sq_le
  apply sub_nonneg.mp
  rcases le_total x (0.41) with h|h
  · have ha : 0≤x-(-0.4) := by linarith
    have hb : 0≤0.41-x := by linarith
    rw [show (1+x)-(1.187+0.421*(x-0.41)-0.115*(x-0.41)^2)^2 = (627042001775*(0.41-x)^4*(x-(-0.4))^0+7700586977000*(0.41-x)^3*(x-(-0.4))^1+6769326090000*(0.41-x)^2*(x-(-0.4))^2+368174000000*(0.41-x)^1*(x-(-0.4))^3+103100000000*(0.41-x)^0*(x-(-0.4))^4) / (100000000000000*(0.81)^4) by ring]
    positivity
  · have ha : 0≤x-(0.41) := by linarith
    have hb : 0≤1-x := by linarith
    rw [show (1+x)-(1.187+0.421*(x-0.41)-0.115*(x-0.41)^2)^2 = (103100000000*(1-x)^4*(x-(0.41))^0+444614000000*(1-x)^3*(x-(0.41))^1+4048960890000*(1-x)^2*(x-(0.41))^2+9165164637000*(1-x)^1*(x-(0.41))^3+5297465647775*(1-x)^0*(x-(0.41))^4) / (100000000000000*(0.59)^4) by ring]
    positivity

theorem s2 (x : ℝ) (hl : -1≤x) (hu : x≤1) :
    1.609+0.310*(x-0.59)-0.075*(x-0.59)^2 ≤ √(2+x) := by
  apply Real.le_sqrt_of_sq_le
  apply sub_nonneg.mp
  rcases le_total x (0.59) with h|h
  · have ha : 0≤x-(-1) := by linarith
    have hb : 0≤0.59-x := by linarith
    rw [show (2+x)-(1.609+0.310*(x-0.59)-0.075*(x-0.59)^2)^2 = (14161164744375*(0.59-x)^4*(x-(-1))^0+54043057650000*(0.59-x)^3*(x-(-1))^1+36237712500000*(0.59-x)^2*(x-(-1))^2+62820000000*(0.59-x)^1*(x-(-1))^3+111900000000*(0.59-x)^0*(x-(-1))^4) / (100000000000000*(1.59)^4) by ring]
    positivity
  · have ha : 0≤x-(0.59) := by linarith
    have hb : 0≤1-x := by linarith
    rw [show (2+x)-(1.609+0.310*(x-0.59)-0.075*(x-0.59)^2)^2 = (111900000000*(1-x)^4*(x-(0.59))^0+546820000000*(1-x)^3*(x-(0.59))^1+3410712500000*(1-x)^2*(x-(0.59))^2+5949047650000*(1-x)^1*(x-(0.59))^3+2957360244375*(1-x)^0*(x-(0.59))^4) / (100000000000000*(0.41)^4) by ring]
    positivity


theorem easy (s : ℝ) (h : 0≤s) (h' : s≤2) :
    1+0.31*s ≤ √(1+s) := by
  apply le_sqrt_of_sq_le; nlinarith

theorem neg (x y z t : ℝ) (hx : -1≤x) (hx' : x≤-0.9) (hy : -1≤y) (hy' : y≤1)
    (hz : -1≤z) (hz' : z≤1) (ht : -1≤t) (ht' : t≤1) (h : x+y+z+t=0) :
    4 ≤ √(1+x+y^2)+√(1+y+z^2)+√(1+z+t^2)+√(1+t+x^2) := by
  rcases le_total z (-0.4) with hz0|hz0
  · have h1 : y≤√(1+x+y^2) := le_sqrt_of_sq_le (by linarith)
    have h3 : t≤√(1+z+t^2) := le_sqrt_of_sq_le (by linarith)
    have h2 := easy (y+z^2) (by nlinarith) (by nlinarith)
    have h4 := easy (t+x^2) (by nlinarith) (by nlinarith)
    rw [← add_assoc] at h2 h4
    nlinarith [sq_nonneg (z+0.4),sq_nonneg (x+0.9)]
  have h1 : 0.7*|y|+2.1*(1+x)≤√(1+x+y^2) := by
    apply le_sqrt_of_sq_le
    have hsq : 0≤(1+x)*(0.1-(1+x)) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hsq,sq_abs y,sq_nonneg y,sq_nonneg (1+x),sq_nonneg (0.7*|y|-2.1*(1+x))]
  have h2 : √(1+z^2)+0.65*y-0.35*|y| ≤ √(1+y+z^2) := by
    have u := sq_sqrt (show 0≤1+z^2 by positivity)
    have v := sqrt_nonneg (1+z^2)
    rcases le_total 0 y with j|j
    · rw [abs_of_nonneg j]
      apply le_sqrt_of_sq_le
      have l : √(1+z^2)≤1.5 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right l j]
    · rw [abs_of_nonpos j]
      apply le_sqrt_of_sq_le
      have l : 1≤√(1+z^2) := by nlinarith
      nlinarith [mul_le_mul_of_nonpos_right l j]
  have h3 : 0.894*√(1+z)+0.448*t ≤ √(1+z+t^2) := by
    apply le_sqrt_of_sq_le
    nlinarith [sq_sqrt (by linarith : 0≤1+z),sq_nonneg (0.448*√(1+z)-0.894*t)]
  have h4 : √(2+t)-(1+x) ≤ √(1+t+x^2) := by
    apply le_sqrt_of_sq_le
    have hh := sq_sqrt (by linarith : 0≤2+t)
    have he : 1≤√(2+t) := by nlinarith [sqrt_nonneg (2+t)]
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (by linarith : 0≤1+x)]
  have h5 : (t-0.59)^2 ≤ 2*(z-0.41)^2+2.2*(|y|+(1+x)) := by
    have hn : |y|≤1 := abs_le.mpr ⟨hy,hy'⟩
    have k := abs_nonneg y
    have hu : (y+(1+x))^2≤1.1*(|y|+(1+x)) := by
      have j : -( |y|+(1+x)) ≤ y+(1+x) := by linarith [neg_le_abs y]
      have l : y+(1+x)≤|y|+(1+x) := by linarith [le_abs_self y]
      nlinarith
    rw [show t-0.59= -(z-0.41)-(y+(1+x)) by linarith]
    nlinarith [sq_nonneg ((z-0.41)-(y+(1+x)))]
  linarith only [h1,h2,h3,h4,h5,h,hx,hz',s0 z hz hz',s1 z hz0 hz',s2 t ht ht',
    sq_nonneg (z-0.41),abs_nonneg y,le_abs_self y]

end Note122
open Real
theorem p122_1_note (x y z t : ℝ) (hx : -1≤x) (hx' : x≤1) (hy : -1≤y) (hy' : y≤1)
    (hz : -1≤z) (hz' : z≤1) (ht : -1≤t) (ht' : t≤1) (h : x+y+z+t=0) :
    4 ≤ √(1+x+y^2)+√(1+y+z^2)+√(1+z+t^2)+√(1+t+x^2) := by
  rcases le_total x (-0.9) with a|a
  · exact Note122.neg x y z t hx a hy hy' hz hz' ht ht' h
  rcases le_total y (-0.9) with b|b
  · linarith only [Note122.neg y z t x hy b hz hz' ht ht' hx hx' (by linarith)]
  rcases le_total z (-0.9) with c|c
  · linarith only [Note122.neg z t x y hz c ht ht' hx hx' hy hy' (by linarith)]
  rcases le_total t (-0.9) with d|d
  · linarith only [Note122.neg t x y z ht d hx hx' hy hy' hz hz' (by linarith)]
  linarith only [h, Note122.basic x y a hx' (by nlinarith),Note122.basic y z b hy' (by nlinarith),
    Note122.basic z t c hz' (by nlinarith),Note122.basic t x d ht' (by nlinarith)]
end VolOneA

#print axioms VolOneA.Note122.basic
#print axioms VolOneA.Note122.s0
#print axioms VolOneA.Note122.s1
#print axioms VolOneA.Note122.s2
#print axioms VolOneA.Note122.easy
#print axioms VolOneA.Note122.neg
#print axioms VolOneA.p122_1_note
