import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
open Real Finset
set_option maxHeartbeats 10000000
namespace ExtraPower
noncomputable def G (r : ℝ) := 10*r^2+6/r^2-16/r-8*r+23
private theorem cert (r u v : ℝ) (hr : 1/2≤r) (e : 5*r^4-2*r^3+4*r-3=0) (hu : 0≤u) (hv : 0≤v) :
    G r*u^2*v^2 ≤ (2*v^2+u^2)*(2*(2*u-v)^2+2*u^2+v^2) := by
  have p : 0<r := by linarith
  have j : G r*r^2=10*r^4+6-16*r-8*r^3+23*r^2 := by unfold G; field_simp; ring
  have h : 0 ≤ (u-r*v)^2*(10*r^2*u^2+(20*r-8)*r^2*u*v+6*v^2) := by
    have : 0≤20*r-8 := by linarith
    positivity
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
  linarith only [h,congrArg (fun a : ℝ => a*(4*u^2*v^2-4*r*u*v^3)) e,
    congrArg (fun a : ℝ => a*u^2*v^2) j]

private theorem pair84 (r : ℝ) (hr : 1/2≤r) (e : 5*r^4-2*r^3+4*r-3=0) (x y z : ℝ) (hx : x≠0) (hy : y≠0) (hz : z≠0) (hp : 0≤x*y) :
    G r/(2*(x+y+z)^2+x^2+y^2+z^2) ≤ 1/x^2+1/y^2+1/z^2 := by
  let t := x+y
  have ht : 0<t^2 := by unfold t; nlinarith [sq_pos_of_ne_zero hx,sq_nonneg y]
  have p : 8/t^2 ≤ 1/x^2+1/y^2 := by
    rw [div_add_div _ _ (pow_ne_zero 2 hx) (pow_ne_zero 2 hy),
      div_le_div_iff₀ ht (by positivity)]
    unfold t
    linarith only [mul_nonneg (sq_nonneg (x-y)) (show 0≤x^2+4*x*y+y^2 by nlinarith)]
  refine le_trans ?_ (add_le_add_right p (1/z^2))
  have v : 0 < 2*(x+y+z)^2+x^2+y^2+z^2 := by positivity
  rw [div_add_div _ _ ht.ne' (pow_ne_zero 2 hz),div_le_div_iff₀ v (by positivity)]
  have f := cert r (|t|/2) |z| hr e (by positivity) (by positivity)
  have b : (2*(|t|/2)-|z|)^2 ≤ (t+z)^2 := by
    have j := neg_le_abs (t*z)
    rw [abs_mul] at j
    rw [show 2*(|t|/2)=|t| by ring,sub_sq,sq_abs,sq_abs]
    linarith only [j]
  rw [div_pow,sq_abs,sq_abs] at f
  have l := mul_le_mul_of_nonneg_left b (show 0≤8*z^2+t^2 by positivity)
  unfold t at *
  linarith only [f,l,mul_nonneg (sq_nonneg (x-y)) (show 0≤8*z^2+(x+y)^2 by positivity)]
theorem q84 (r : ℝ) (hr : 1/2≤r) (e : 5*r^4-2*r^3+4*r-3=0) (a b c : ℝ) (ha : 2*a-b≠0) (hb : 2*b-c≠0) (hc : 2*c-a≠0) :
    G r/(7*(a^2+b^2+c^2)) ≤ 1/(2*a-b)^2+1/(2*b-c)^2+1/(2*c-a)^2 := by
  have aux (x y z : ℝ) (hx : x≠0) (hy : y≠0) (hz : z≠0) :
      G r/(2*(x+y+z)^2+x^2+y^2+z^2) ≤ 1/x^2+1/y^2+1/z^2 := by
    rcases le_total 0 (x*y) with h|h
    · exact pair84 r hr e x y z hx hy hz h
    rcases le_total 0 (y*z) with j|j
    · convert pair84 r hr e y z x hy hz hx j using 1 <;> ring
    have k : 0≤z*x := by
      apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero hy)
      linarith only [mul_nonneg_of_nonpos_of_nonpos h j]
    convert pair84 r hr e z x y hz hx hy k using 1 <;> ring
  rw [show 7*(a^2+b^2+c^2)=2*((2*a-b)+(2*b-c)+(2*c-a))^2+(2*a-b)^2+(2*b-c)^2+(2*c-a)^2 by ring]
  exact aux _ _ _ ha hb hc


theorem optimal84 : ∃ r : ℝ, 1/2≤r ∧ 5*r^4-2*r^3+4*r-3=0 ∧
    IsGreatest {k : ℝ | ∀ a b c : ℝ, 2*a-b≠0 → 2*b-c≠0 → 2*c-a≠0 →
      k/(7*(a^2+b^2+c^2)) ≤ 1/(2*a-b)^2+1/(2*b-c)^2+1/(2*c-a)^2} (G r) ∧
    IsLeast (G '' Set.Ici (1/2)) (G r) := by
  let f := fun x : ℝ => 5*x^4-2*x^3+4*x-3
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (show (1:ℝ)/2≤1 by norm_num)
    (show ContinuousOn f (Set.Icc (1/2) 1) by unfold f; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (f (1/2)) (f 1) by norm_num [f])
  have b (k : ℝ) (h : ∀ a b c : ℝ, 2*a-b≠0 → 2*b-c≠0 → 2*c-a≠0 →
      k/(7*(a^2+b^2+c^2)) ≤ 1/(2*a-b)^2+1/(2*b-c)^2+1/(2*c-a)^2)
      (x : ℝ) (hx : 1/2≤x) : k ≤ G x := by
    have hp : 0<x := by linarith
    let a := (6*x-1)/7
    let b := (5*x-2)/7
    let c := (3*x-4)/7
    have u : 2*a-b=x := by unfold a b; ring
    have v : 2*b-c=x := by unfold b c; ring
    have w : 2*c-a= -1 := by unfold c a; ring
    have l := h a b c (by linarith) (by linarith) (by linarith)
    have ap : 0<a := by unfold a; linarith
    rw [u,v,w,div_le_iff₀ (by positivity)] at l
    refine l.trans_eq ?_
    unfold G a b c
    field_simp
    ring
  have h := q84 r hr.1 he
  refine ⟨r,hr.1,he,⟨h,fun k hk => b k hk r hr.1⟩,⟨r,hr.1,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact b _ h x hx
end ExtraPower


namespace ExtraPower
theorem root_unique (x y : ℝ) (hx : 1/2≤x) (hy : 1/2≤y)
    (fx : 5*x^4-2*x^3+4*x-3=0) (fy : 5*y^4-2*y^3+4*y-3=0) : x=y := by
  have px : 0<x := by linarith
  have py : 0<y := by linarith
  have p : 0<5*y-2 := by linarith
  apply mul_right_cancel₀ (show (5*y-2)*(y^2+x*y+x^2)+5*x^3+4≠0 by positivity)
  linarith only [fx,fy]
end ExtraPower

#print axioms ExtraPower.q84
#print axioms ExtraPower.optimal84
#print axioms ExtraPower.root_unique
