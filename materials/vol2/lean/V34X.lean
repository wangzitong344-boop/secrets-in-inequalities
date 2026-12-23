import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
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
open Filter
open scoped Topology
private lemma logDeriv37 (u : ℝ) (hu : 0<u) : HasDerivAt Real.log (1/u) u := by
  rw [hasDerivAt_iff_tendsto_slope]
  have q : Tendsto (fun x : ℝ => 1/x) (𝓝[≠] u) (𝓝 (1/u)) :=
    tendsto_const_nhds.div (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hu.ne'
  have l : Tendsto (fun x : ℝ => min (1/u) (1/x)) (𝓝[≠] u) (𝓝 (1/u)) := by
    simpa only [min_self] using (tendsto_const_nhds (x:=1/u)).min q
  have r : Tendsto (fun x : ℝ => max (1/u) (1/x)) (𝓝[≠] u) (𝓝 (1/u)) := by
    simpa only [max_self] using (tendsto_const_nhds (x:=1/u)).max q
  have b : ∀ᶠ x in 𝓝[≠] u, min (1/u) (1/x)≤slope Real.log u x ∧
      slope Real.log u x≤max (1/u) (1/x) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu)] with x hx hx0
    change x≠u at hx
    change 0<x at hx0
    rw [slope_def_field]
    have h1 : 1/x*(x-u)≤Real.log x-Real.log u := by
      rw [← Real.log_div hx0.ne' hu.ne',show 1/x*(x-u)=1-(x/u)⁻¹ by field_simp]
      exact Real.one_sub_inv_le_log_of_pos (by positivity)
    have h2 : Real.log x-Real.log u≤1/u*(x-u) := by
      rw [← Real.log_div hx0.ne' hu.ne',show 1/u*(x-u)=x/u-1 by field_simp]
      exact Real.log_le_sub_one_of_pos (by positivity)
    rcases lt_or_gt_of_ne hx with hx|hx
    · exact ⟨(min_le_left _ _).trans ((le_div_iff_of_neg (sub_neg.mpr hx)).mpr h2),
        (div_le_iff_of_neg (sub_neg.mpr hx) |>.mpr h1).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans ((le_div_iff₀ (sub_pos.mpr hx)).mpr h1),
        (div_le_iff₀ (sub_pos.mpr hx) |>.mpr h2).trans (le_max_left _ _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l r (b.mono fun _ h => h.1) (b.mono fun _ h => h.2)

private lemma fourth37 (u : ℝ) : HasDerivAt (fun x : ℝ => x^4) (4*u^3) u := by
  have d := (hasDerivAt_id' u).mul (hasDerivAt_id' u)
  convert d.mul d using 1
  · ext z;dsimp;ring
  · dsimp;ring

private lemma tangent37 (u : ℝ) (hu : 0<u) (hu1 : u≤8/5) :
    8*(2-√2)*Real.log (√2-1)+4 ≤ 8*(2-√2)*Real.log (2/u-1)+u^4 := by
  let w := fun x : ℝ => x^4*(2-x)
  have wd (x : ℝ) : HasDerivAt w (x^3*(8-5*x)) x := by
    convert (fourth37 x).mul ((hasDerivAt_const x (2:ℝ)).sub (hasDerivAt_id' x)) using 1
    dsimp
    ring
  have wm : MonotoneOn w (Set.Icc 0 (8/5)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun x => x^3*(8-5*x)) (convex_Icc _ _)
    · exact fun x _ => (wd x).continuousAt.continuousWithinAt
    · exact fun x _ => (wd x).hasDerivWithinAt
    · intro x hx
      have z : 0≤x ∧ x≤8/5 := Set.mem_Icc.mp (interior_subset hx)
      exact mul_nonneg (pow_nonneg z.1 _) (by linarith [z.2])
  let p := (√2:ℝ)
  have p0 : 0<p := by dsimp [p]; positivity
  have p2 : p^2=2 := Real.sq_sqrt (by norm_num)
  have p4 : p^4=4 := by rw [show p^4=(p^2)^2 by ring,p2];norm_num
  have p1 : p≤8/5 := by nlinarith
  have wp : w p = 4*(2-p) := by dsimp [w]; rw [p4]
  let F := fun x : ℝ => 8*(2-p)*(Real.log (2-x)-Real.log x)+x^4
  let D := fun x : ℝ => 4*(w x-w p)/(x*(2-x))
  have deriv (x : ℝ) (hx : 0<x) (hx1 : x≤8/5) : HasDerivAt F (D x) x := by
    have z : 0<2-x := by linarith
    have q := (logDeriv37 (2-x) z).comp x ((hasDerivAt_const x (2:ℝ)).sub (hasDerivAt_id' x))
    convert (((q.sub (logDeriv37 x hx)).const_mul (8*(2-p))).add (fourth37 x)) using 1
    dsimp [D]
    rw [wp]
    dsimp [w]
    field_simp
    ring
  have ge : F p≤F u := by
    rcases le_total p u with h|h
    · have m : MonotoneOn F (Set.Icc p (8/5)) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=D) (convex_Icc _ _)
        · exact fun x hx => (deriv x (p0.trans_le hx.1) hx.2).continuousAt.continuousWithinAt
        · intro x hx
          have z := Set.mem_Icc.mp (interior_subset hx)
          exact (deriv x (p0.trans_le z.1) z.2).hasDerivWithinAt
        · intro x hx
          have z := Set.mem_Icc.mp (interior_subset hx)
          exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (wm ⟨p0.le,p1⟩
            ⟨p0.le.trans z.1,z.2⟩ z.1))) (mul_nonneg (p0.le.trans z.1) (by linarith [z.2]))
      exact m ⟨le_rfl,p1⟩ ⟨h,hu1⟩ h
    · have m : AntitoneOn F (Set.Icc u p) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=D) (convex_Icc _ _)
        · exact fun x hx => (deriv x (hu.trans_le hx.1) (hx.2.trans p1)).continuousAt.continuousWithinAt
        · intro x hx
          have z := Set.mem_Icc.mp (interior_subset hx)
          exact (deriv x (hu.trans_le z.1) (z.2.trans p1)).hasDerivWithinAt
        · intro x hx
          have z := Set.mem_Icc.mp (interior_subset hx)
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
            (sub_nonpos.mpr (wm ⟨hu.le.trans z.1,z.2.trans p1⟩ ⟨p0.le,p1⟩ z.2)))
            (mul_nonneg (hu.le.trans z.1) (by linarith [z.2]))
      exact m ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
  dsimp [F] at ge
  rw [← Real.log_div (by linarith : 2-p≠0) p0.ne',← Real.log_div (by linarith : 2-u≠0) hu.ne',
    show (2-p)/p=p-1 by field_simp;linarith,show (2-u)/u=2/u-1 by field_simp,p4] at ge
  exact ge

private lemma term37 (x y : ℝ) (hx : 0<x) (hy : 0<y) (h : x^2+y^2≤3) :
    0<2/√(x+y)-1 ∧
    8*(2-√2)*Real.log (√2-1)+4 ≤ 8*(2-√2)*Real.log (2/√(x+y)-1)+(x+y)^2 := by
  have hp : 0<√(x+y) := by positivity
  have e : (√(x+y))^2=x+y := Real.sq_sqrt (by positivity)
  have l : x+y≤5/2 := by nlinarith [sq_nonneg (x-y)]
  have m : √(x+y)≤8/5 := by nlinarith
  constructor
  · rw [sub_pos,lt_div_iff₀ hp];linarith
  · have q := tangent37 _ hp m
    rw [show (√(x+y))^4=((√(x+y))^2)^2 by ring,e] at q
    exact q

theorem prac37 (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (h : x^2+y^2+z^2=3) :
    (√2-1)^3 ≤ (2/√(x+y)-1)*(2/√(y+z)-1)*(2/√(z+x)-1) := by
  obtain ⟨ap,a⟩ := term37 x y hx hy (by nlinarith)
  obtain ⟨bp,b⟩ := term37 y z hy hz (by nlinarith)
  obtain ⟨cp,c⟩ := term37 z x hz hx (by nlinarith)
  have p : (√2:ℝ)^2=2 := Real.sq_sqrt (by norm_num)
  have p0 : 0<√2-1 := by nlinarith [Real.sqrt_nonneg 2]
  have p1 : 0<8*(2-√2) := by nlinarith
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity : (2/√(x+y)-1)*(2/√(y+z)-1)≠0) cp.ne',Real.log_mul ap.ne' bp.ne']
  apply le_of_mul_le_mul_left _ p1
  norm_num
  linarith only [a,b,c,h,sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]

end V34

#print axioms V34.prac37
