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
namespace V2S
private theorem productBound (x y a b c d : ℝ) (hy : 0≤y) (hxy : y≤x)
    (hs : a+b+c+d=3*x+y) (ht : a^2+b^2+c^2+d^2=3*x^2+y^2) :
    x^3*y ≤ a*b*c*d := by
  let u := x-a
  let v := x-b
  let w := x-c
  let z := x-d
  let t := x-y
  have s : u+v+w+z=t := by unfold u v w z t; linarith
  have m : u^2+v^2+w^2+z^2=t^2 := by
    unfold u v w z t
    linarith only [ht, congrArg (fun r : ℝ => r*x) hs]
  have q : u*v+v*w+w*z+z*u+u*w+v*z=0 := by
    linarith only [m,congrArg (fun r : ℝ => r^2) s]
  have tp : 0 ≤ t := sub_nonneg.mpr hxy
  have all : u≤t ∧ v≤t ∧ w≤t ∧ z≤t := by
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg u,sq_nonneg v,sq_nonneg w,sq_nonneg z]
  obtain ⟨hu,hv,hw,hz⟩ := all
  have e : u*v*w+v*w*z+w*z*u+z*u*v ≤ 0 := by
    have g : u^3+v^3+w^3+z^3 ≤ t^3 := by
      linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg u),
        mul_le_mul_of_nonneg_left hv (sq_nonneg v),mul_le_mul_of_nonneg_left hw (sq_nonneg w),
        mul_le_mul_of_nonneg_left hz (sq_nonneg z),congrArg (fun r : ℝ => r*t) m]
    linarith only [g,congrArg (fun r : ℝ => r^3) s,congrArg (fun r : ℝ => r*(u+v+w+z)) q]
  have p := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv))
    (mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hz))
  have r := mul_nonpos_of_nonneg_of_nonpos hy e
  have j : x^3*y ≤ (x-u)*(x-v)*(x-w)*(x-z) := by
    unfold t at p s
    linarith only [p,r,congrArg (fun h : ℝ => h*((x-y)^3-x^3)) s,
      congrArg (fun h : ℝ => h*(x^2-(x-y)^2)) q]
  unfold u v w z at j
  linarith only [j]

private theorem reduce4 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (h : 3*(a^2+b^2+c^2+d^2) ≤ (a+b+c+d)^2) :
    ∃ x y : ℝ, 0≤y ∧ y≤x ∧ a+b+c+d = 3*x+y ∧ a^2+b^2+c^2+d^2 = 3*x^2+y^2 ∧
      a*b+b*c+c*d+d*a+a*c+b*d = 3*x^2+3*x*y ∧ x^3*y≤a*b*c*d := by
  let p := a+b+c+d
  let q := a^2+b^2+c^2+d^2
  have hp : 0≤p := by unfold p; positivity
  have hm : 0≤(4*q-p^2)/3 := by
    unfold q p
    linarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
      sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
  let t := √((4*q-p^2)/3)
  have ht : t^2=(4*q-p^2)/3 := Real.sq_sqrt hm
  have ht0 : 0≤t := Real.sqrt_nonneg _
  have hl : 3*t≤p := by
    change 3*q≤p^2 at h
    by_contra! w
    have j := mul_pos (sub_pos.mpr w) (show 0 < 3*t+p by linarith only [hp,w])
    dsimp [t,p,q] at ht h j
    linarith only [ht,h,j]
  let x := (p+t)/4
  let y := (p-3*t)/4
  have hy : 0≤y := by unfold y; exact div_nonneg (sub_nonneg.mpr hl) (by norm_num)
  have hxy : y≤x := by unfold x y; linarith only [ht0]
  have hs : a+b+c+d=3*x+y := by unfold x y p; ring
  have hh : a^2+b^2+c^2+d^2=3*x^2+y^2 := by
    change q=_
    unfold x y
    linarith only [ht]
  exact ⟨x,y,hy,hxy,hs,hh,by linarith only [hh,congrArg (fun r : ℝ => r^2) hs],
    productBound x y a b c d hy hxy hs hh⟩

theorem ex234 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (h : a^2+b^2+c^2+d^2=3) : a*b+b*c+c*d+d*a+a*c+b*d≤a+b+c+d+2*a*b*c*d := by
  rcases le_total (3*(a^2+b^2+c^2+d^2)) ((a+b+c+d)^2) with l|l
  · obtain ⟨x,y,hy,hm,hs,ht,hq,hp⟩ := reduce4 a b c d ha hb hc hd l
    have hx : 0≤x := hy.trans hm
    have hk : x≤1 := by nlinarith
    have p : (2*x^2+2*x-1)*y ≤ 3*x := by nlinarith [mul_le_mul_of_nonneg_right (show 2*x^2+2*x-1≤3 by nlinarith) hy]
    linarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr p), hs,hq,hp]
  have hm : a+b+c+d≤3 := by nlinarith
  linarith only [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 1+a+b+c+d by positivity),
    h,show 0≤a*b*c*d by positivity]

theorem ex235 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (h : a^2+b^2+c^2+d^2=4) : a*b+b*c+c*d+d*a+a*c+b*d≤1+a+b+c+d+a*b*c*d := by
  rcases le_total (3*(a^2+b^2+c^2+d^2)) ((a+b+c+d)^2) with l|l
  · obtain ⟨x,y,hy,hm,hs,ht,hq,hp⟩ := reduce4 a b c d ha hb hc hd l
    have hx : 1≤x := by nlinarith
    have e : 0≤1+3*x-3*x^2 := by nlinarith
    have g : 0≤3*(x-1)^2*(3*x^2-1) := mul_nonneg (by positivity) (by nlinarith)
    have k : y≤1+3*x-3*x^2 := by
      have o : y^2≤(1+3*x-3*x^2)^2 := by linarith only [g,h,ht]
      nlinarith only [o,e,hy]
    have m := mul_nonneg (mul_nonneg (sq_nonneg (x-1)) (show 0≤x+2 by linarith)) hy
    linarith only [m,k,hs,hq,hp]
  have hm : a+b+c+d≤7/2 := by nlinarith
  have n := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 3/2+a+b+c+d by positivity)
  linarith only [n,h,show 0≤a*b*c*d by positivity]
end V2S

#print axioms V2S.ex234
#print axioms V2S.ex235
