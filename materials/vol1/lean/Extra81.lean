import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
open Real
set_option maxHeartbeats 10000000
namespace Extra81
noncomputable def w (a t : ℝ) := 2/(1+√(1+t*a))

theorem param (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    ∃ t : ℝ, 0<t ∧ w a t+w b t+w c t=1 := by
  let f := fun t => w a t+w b t+w c t
  let T := 25/a+25/b+25/c
  have ht : 0<T := by unfold T; positivity
  have low (x : ℝ) (hx : 0<x) (h : 25/x ≤ T) : w x T ≤ 1/3 := by
    have j := (div_le_iff₀ hx).mp h
    have p := Real.sq_sqrt (show 0≤1+T*x by positivity)
    have q := sqrt_nonneg (1+T*x)
    unfold w
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have l : f T ≤ 1 := by
    unfold f
    linarith only [low a ha (by unfold T; linarith [show 0<25/b by positivity,show 0<25/c by positivity]),
      low b hb (by unfold T; linarith [show 0<25/a by positivity,show 0<25/c by positivity]),
      low c hc (by unfold T; linarith [show 0<25/a by positivity,show 0<25/b by positivity])]
  have z : f 0=3 := by norm_num [f,w]
  obtain ⟨t,h,e⟩ := intermediate_value_Icc' ht.le
    (show ContinuousOn f (Set.Icc 0 T) by unfold f w; fun_prop (disch := intros; positivity))
    (show (1:ℝ)∈Set.Icc (f T) (f 0) from ⟨l,by linarith⟩)
  exact ⟨t,h.1.lt_of_ne (by intro u; rw [← u] at e; linarith),e⟩

theorem bound (a b c x y z t : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (ht : 0<t) (h : w a t+w b t+w c t=1)
    (e : a*x^2+b*y^2+c*z^2=x*y*z) :
    (1+√(1+t*a))*(1+√(1+t*b))*(1+√(1+t*c))/t ≤ x+y+z := by
  let S := x+y+z
  let T := t*(x*y*z)/8
  have hs : 0<S := by unfold S; positivity
  have hp : 0<T := by unfold T; positivity
  have aux (u d : ℝ) (hu : 0<u) (hd : 0<d) :
      log (u/w d t) ≤ w d t*log S+(1-w d t)/2*log T+
        u/S-w d t+(t*d*u^2/8)/T-(1-w d t)/2 := by
    have hw : 0<w d t := by unfold w; positivity
    have q : w d t≤1 := by
      unfold w; rw [div_le_one (by positivity)]
      nlinarith [sq_sqrt (show 0≤1+t*d by positivity),sqrt_nonneg (1+t*d)]
    have g : (1-w d t)*(u/w d t)^2=t*d*u^2/4 := by
      unfold w
      field_simp
      linarith only [congrArg (fun v : ℝ => v*u^2*(1+√(1+t*d))) (sq_sqrt (show 0≤1+t*d by positivity))]
    let v := u/w d t
    have hv : 0<v := div_pos hu hw
    have j := log_le_sub_one_of_pos (div_pos hv hs)
    have k := log_le_sub_one_of_pos (div_pos (pow_pos hv 2) hp)
    rw [log_div hv.ne' hs.ne'] at j
    rw [log_div (pow_pos hv 2).ne' hp.ne',log_pow] at k
    norm_num at k
    have m := mul_le_mul_of_nonneg_left j hw.le
    have n := mul_le_mul_of_nonneg_left k (sub_nonneg.mpr q)
    rw [mul_sub _ (_/S),← mul_div_assoc,show w d t*v=u by unfold v; field_simp] at m
    rw [mul_add,mul_sub _ (_/T),← mul_div_assoc,show (1-w d t)*v^2=t*d*u^2/4 from g] at n
    unfold v at m n
    rw [show t*d*u^2/8/T=(t*d*u^2/4/T)/2 by ring]
    linarith only [m,n]
  have r : x/S+y/S+z/S=1 := by rw [← add_div,← add_div]; exact div_self hs.ne'
  have p : t*a*x^2/8/T+t*b*y^2/8/T+t*c*z^2/8/T=1 := by
    rw [← add_div,← add_div,div_eq_iff hp.ne']
    unfold T
    linarith only [congrArg (fun v => t*v) e]
  have j : (x/w a t)*(y/w b t)*(z/w c t) ≤ S*T := by
    unfold w
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_mul hs.ne' hp.ne']
    change log (x/w a t)+log (y/w b t)+log (z/w c t) ≤ log S+log T
    linarith only [aux x a hx ha,aux y b hy hb,aux z c hz hc,r,p,h,
      congrArg (fun v => v*log S) h,congrArg (fun v => v*log T) h]
  unfold w S T at j
  rw [div_le_iff₀ ht]
  apply le_of_mul_le_mul_right _ (show 0<x*y*z by positivity)
  simp only [div_div_eq_mul_div] at j
  linarith only [j]
end Extra81

#print axioms Extra81.param
#print axioms Extra81.bound
