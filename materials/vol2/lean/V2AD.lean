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
namespace V2AD

private theorem cyclicGap (G : ℝ → ℝ → ℝ → ℝ)
    (rot : ∀ a b c, G a b c = G b c a)
    (up : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ G (x+y+z) (y+z) z)
    (dn : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ G (y+z) (x+y+z) z)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ G a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ G u v w := by
    rcases le_total v u with h | h
    · convert up (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert dn (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · rw [← rot c a b]
      exact aux c a b hb j (j.trans h)
  · rcases le_total a b with j | j
    · rw [rot]
      exact aux b c a ha j h
    · rw [← rot c a b]
      exact aux c a b hb (j.trans h) j

private noncomputable def G (a b c : ℝ) :=
  √3*(a+b+c)+(1-√3/2)*(|a-b|+|b-c|+|c-a|) -
   (√(a*(a+b+c)+(b-c)^2/4)+√(b*(a+b+c)+(c-a)^2/4)+√(c*(a+b+c)+(a-b)^2/4))
private theorem rot (a b c : ℝ) : G a b c = G b c a := by
  unfold G
  rw [show b+c+a=a+b+c by ring]
  ring
private theorem sw (a b c : ℝ) : G a b c = G b a c := by
  unfold G
  rw [show b+a+c=a+b+c by ring,abs_sub_comm b a,abs_sub_comm a c,abs_sub_comm c b,
      sub_sq_comm b a,sub_sq_comm a c,sub_sq_comm c b]
  ring
private theorem coeff (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    let u := √3*(y+3*z)/3+(x+y)
    let v := √3*(y+3*z)/3+(x+y)/2
    let s := x+2*y+3*z
    v*((x+y+z)*s+y^2/4)+u*((y+z)*s+(x+y)^2/4)+u*(z*s+x^2/4) ≤ (u+2*v)*u*v := by
  let r := √3
  have hr : r^2=3 := Real.sq_sqrt (by norm_num)
  have he : 0≤r := by unfold r; positivity
  have ht : 5/3≤r := by nlinarith
  have hv : r≤2 := by nlinarith
  have t1 : 0≤r-1 := by linarith
  have t2 : 0≤3*r-4 := by linarith
  have t3 : 0≤3*r/2-29/24 := by linarith
  have t4 : 0≤5*r/2-1/2 := by linarith
  have t5 : 0≤12-6*r := by linarith
  have t6 : 0≤r/3-5/24 := by linarith
  have t7 : 0≤7/2-r := by linarith
  have P : 0≤(r-1)*x^2*y+(3*r-4)*x^2*z+(3*r/2-29/24)*x*y^2+(5*r/2-1/2)*x*y*z+
      (12-6*r)*x*z^2+(r/3-5/24)*y^3+(7/2-r)*y^2*z+(12-6*r)*y*z^2 := by positivity
  have Q := congrArg (fun t : ℝ => t*(y+3*z)^2*(2*r*y+6*r*z+13*x+13*y)) hr
  unfold r at P Q
  dsimp
  linear_combination P - Q / 18
private theorem ord (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0 ≤ G (x+y+z) (y+z) z := by
  let u := √3*(y+3*z)/3+(x+y)
  let v := √3*(y+3*z)/3+(x+y)/2
  let s := x+2*y+3*z
  let a := (x+y+z)*s+y^2/4
  let b := (y+z)*s+(x+y)^2/4
  let c := z*s+x^2/4
  have hs : 0≤s := by unfold s; positivity
  rcases hs.eq_or_lt with h|h
  · unfold s at h
    rw [show x=0 by linarith,show y=0 by linarith,show z=0 by linarith]
    norm_num [G]
  have hu : 0<u := by
    unfold u
    have m := mul_pos (show 0<√3 by positivity) h
    unfold s at m
    rcases lt_or_eq_of_le hx with k|k
    · positivity
    have g : 0<y+3*z := by unfold s at h; linarith
    positivity
  have hv : 0<v := by
    unfold u at hu
    unfold v
    linarith [mul_nonneg (sqrt_nonneg 3) (by positivity : 0≤y+3*z)]
  have j : v*a+u*b+u*c ≤ (u+2*v)*u*v := coeff x y z hx hy hz
  have k : √a+√b+√c ≤ u+2*v := by
    have A : 0≤a := by unfold a; positivity
    have B : 0≤b := by unfold b; positivity
    have C : 0≤c := by unfold c; positivity
    apply le_of_mul_le_mul_right _ (mul_pos hu hv)
    linarith only [j,mul_nonneg hv.le (sq_nonneg (√a-u)),mul_nonneg hu.le (sq_nonneg (√b-v)),
      mul_nonneg hu.le (sq_nonneg (√c-v)),congrArg (fun t : ℝ => t*v) (sq_sqrt A),
      congrArg (fun t : ℝ => t*u) (sq_sqrt B),congrArg (fun t : ℝ => t*u) (sq_sqrt C)]
  unfold G
  rw [show x+y+z-(y+z)=x by ring,show y+z-z=y by ring,show z-(x+y+z)=-(x+y) by ring,
      abs_of_nonneg hx,abs_of_nonneg hy,abs_neg,abs_of_nonneg (add_nonneg hx hy),neg_sq,
      show x+y+z+(y+z)+z=s by unfold s; ring]
  apply sub_nonneg.mpr
  apply k.trans
  unfold u v s
  exact le_of_eq (by ring)
theorem q26 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a+b+c=1) :
    √(a+(b-c)^2/4)+√(b+(c-a)^2/4)+√(c+(a-b)^2/4) ≤
      √3+(1-√3/2)*(|a-b|+|b-c|+|c-a|) := by
  have j := cyclicGap G rot ord (by intro x y z hx hy hz; rw [sw]; exact ord x y z hx hy hz) a b c ha hb hc
  unfold G at j
  rw [h] at j
  simpa only [mul_one] using sub_nonneg.mp j
end V2AD

#print axioms V2AD.q26
