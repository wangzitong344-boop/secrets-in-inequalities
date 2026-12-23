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
namespace V2AP
noncomputable def H (p x : ℝ) := p^2*x^3+(2*p-p^2-p^3)*x^2+(1+p-2*p^2)*x-p
theorem ex2511_endpoints (p : ℝ) (hp : 1≤p) :
    H p p=p^2*(1-p^2) ∧ H p p≤0 ∧ H p (p+1)=3*p^2+3*p+1 ∧ 0<H p (p+1) := by
  have j : H p p=p^2*(1-p^2) := by unfold H; ring
  have k : H p (p+1)=3*p^2+3*p+1 := by unfold H; ring
  exact ⟨j,by rw [j]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p) (by nlinarith),
    k,by rw [k]; nlinarith⟩
theorem ex2511_monotone (p : ℝ) (hp : 1≤p) :
    StrictMonoOn (fun x : ℝ => H p x / x^2) (Set.Ioi (0:ℝ)) := by
  intro x hx y hy h
  change 0<x at hx
  change 0<y at hy
  have h0 : 0<p := by linarith
  have i : 0≤p-1 := by linarith
  have d := sub_pos.mpr h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  apply sub_pos.mp
  rw [show H p y*x^2-H p x*y^2=(y-x)*(p^2*x^2*y^2+(p-1)*(2*p+1)*x*y+p*x+p*y) by unfold H; ring]
  positivity
theorem ex2511_root (p : ℝ) (hp : 1≤p) :
    ∃ x : ℝ, 0<x ∧ H p x=0 ∧ (∀ y : ℝ, 0<y → H p y=0 → y=x) ∧
      p≤x ∧ x<p+1 ∧ √p≤√x ∧ √x<√(p+1) := by
  obtain ⟨_,hl,_,hr⟩ := ex2511_endpoints p hp
  have h : Continuous (H p) := by unfold H; fun_prop
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc (show p≤p+1 by linarith) h.continuousOn
    (show (0:ℝ)∈Set.Icc (H p p) (H p (p+1)) from ⟨hl,hr.le⟩)
  obtain ⟨hx1,hx2⟩ := hx
  have h0 : 0<x := by linarith
  have h1 : x<p+1 := lt_of_le_of_ne hx2 (by intro i; rw [i] at e; linarith)
  refine ⟨x,h0,e,?_,hx1,h1,Real.sqrt_le_sqrt hx1,Real.sqrt_lt_sqrt h0.le h1⟩
  intro y hy ey
  apply (ex2511_monotone p hp).injOn hy h0
  simp only [ey,e,zero_div]
theorem ex2511_polynomial (p a : ℝ) (hp : 0<p) (ha : 0<a) :
    p*a^2*(p*a^2+1)^2*((1-p*a^2)/(p*a^2+1)^2+1/p-1/a^2)=H p (a^2) := by
  unfold H
  field_simp
  ring
theorem ex2511_shift (u : ℝ) :
    u*(1+8/(u^2+1))=3*√3+(u-√3)^3/(u^2+1) := by
  have j := sq_sqrt (show (0:ℝ)≤3 by norm_num)
  field_simp
  linear_combination (√3-3*u)*j
private theorem gpoly (t : ℝ) (ht : √3≤t) :
    3*√3*t*(t^4+t^2+1)<(t^2+1)*(2*t+2*(t^4+t^2+1)) := by
  obtain ⟨x,hx,e⟩ : ∃ x : ℝ, 0≤x ∧ t=x+√3 := ⟨t-√3,by linarith,by ring⟩
  let r := √3
  have j : r^2=3 := sq_sqrt (by norm_num)
  have k : 0≤r := sqrt_nonneg _
  have m : 0<8*r-13 := by nlinarith
  have n : 0≤20-r := by nlinarith
  have l : 0<2*x^6+9*r*x^5+49*x^4+2*x^3+43*r*x^3+6*r*x^2+49*x^2+(20-r)*x+(8*r-13) := by positivity
  rw [e]
  unfold r at l j
  linear_combination l + ((√3)^4+3*(√3)^3*x+2*(√3)^2-√3*(10*x^3-2*x+2)-15*x^4-15*x^2-6*x+5)*j
theorem ex2511_g (p x : ℝ) (hp : 3≤p) (hx : p≤x) (hx' : x≤p+1) :
    3*√3/(p+1)<2/(p^2+p+1)+2/√p ∧
    2/(p^2+p+1)+2/√p ≤ √x/(p*x+1)+(p+x)/(p*√x) := by
  have h : 0<p := by linarith
  have h0 : 0<x := by linarith
  have ht : 0<√p := by positivity
  have hu : 0<√x := by positivity
  have e := sq_sqrt h.le
  have f := sq_sqrt h0.le
  have g := sq_sqrt (by positivity : 0≤p+1)
  constructor
  · have j := gpoly (√p) (sqrt_le_sqrt hp)
    rw [show (√p)^4=p^2 by rw [show 4=2*2 by rfl,pow_mul,e],e] at j
    field_simp
    try rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [j]
  apply add_le_add
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have t : 2≤√(p+1) := by nlinarith [sqrt_nonneg (p+1)]
    have s : 1≤√x := by nlinarith
    have v := sqrt_le_sqrt hx'
    have w : 0≤p*√(p+1)*√x-1 := by
      have y : 1≤p*√(p+1) := by nlinarith
      nlinarith only [y,s]
    linarith only [mul_nonneg (sub_nonneg.mpr v) w,
      mul_le_mul_of_nonneg_right t (show 0≤p*x+1 by positivity),
      congrArg (fun u : ℝ => u*p*√x) g,congrArg (fun u : ℝ => u*p*√(p+1)) f]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg ht.le (sq_nonneg (√x-√p)),
    congrArg (fun u : ℝ => u*√p) f,congrArg (fun u : ℝ => u*(√p-2*√x)) e]
end V2AP

#print axioms V2AP.ex2511_endpoints
#print axioms V2AP.ex2511_monotone
#print axioms V2AP.ex2511_root
#print axioms V2AP.ex2511_polynomial
#print axioms V2AP.ex2511_shift
#print axioms V2AP.ex2511_g
