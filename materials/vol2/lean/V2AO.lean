import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv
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
open Real
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000
namespace V2AO
open Set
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

private lemma expDeriv439 (u : ℝ) : HasDerivAt Real.exp (Real.exp u) u := by
  rw [hasDerivAt_iff_tendsto_slope]
  have q : Tendsto Real.exp (𝓝[≠] u) (𝓝 (Real.exp u)) := Real.continuous_exp.continuousWithinAt
  have l : Tendsto (fun x : ℝ => min (Real.exp u) (Real.exp x)) (𝓝[≠] u) (𝓝 (Real.exp u)) := by
    simpa only [min_self] using (tendsto_const_nhds (x:=Real.exp u)).min q
  have r : Tendsto (fun x : ℝ => max (Real.exp u) (Real.exp x)) (𝓝[≠] u) (𝓝 (Real.exp u)) := by
    simpa only [max_self] using (tendsto_const_nhds (x:=Real.exp u)).max q
  have b : ∀ᶠ x in 𝓝[≠] u, min (Real.exp u) (Real.exp x)≤slope Real.exp u x ∧
      slope Real.exp u x≤max (Real.exp u) (Real.exp x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x≠u at hx
    rw [slope_def_field]
    have z (a b : ℝ) : Real.exp a*(b-a)≤Real.exp b-Real.exp a := by
      have w := Real.add_one_le_exp (b-a)
      rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at w
      linarith
    rcases lt_or_gt_of_ne hx with hx|hx
    · exact ⟨(min_le_right _ _).trans ((le_div_iff_of_neg (sub_neg.mpr hx)).mpr (by linarith [z x u])),
        (div_le_iff_of_neg (sub_neg.mpr hx) |>.mpr (z u x)).trans (le_max_left _ _)⟩
    · exact ⟨(min_le_left _ _).trans ((le_div_iff₀ (sub_pos.mpr hx)).mpr (z u x)),
        (div_le_iff₀ (sub_pos.mpr hx) |>.mpr (by linarith [z x u])).trans (le_max_right _ _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l r (b.mono fun _ h => h.1) (b.mono fun _ h => h.2)

private lemma rpowD439 (u k : ℝ) (hu : 0<u) :
    HasDerivAt (fun t : ℝ => t^k) (k*u^k/u) u := by
  have d := (expDeriv439 (Real.log u*k)).comp u ((logDeriv37 u hu).mul_const k)
  have d' : HasDerivAt (fun t : ℝ => Real.exp (Real.log t*k)) (k*u^k/u) u := by
    convert d using 1
    rw [Real.rpow_def_of_pos hu]
    ring
  apply d'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with x hx
  exact Real.rpow_def_of_pos hx _

private lemma rd (x q : ℝ) (hx : 0<x) : HasDerivAt (fun y : ℝ => y^q) (q*x^(q-1)) x := by
  rw [Real.rpow_sub_one hx.ne',←mul_div_assoc]
  exact rpowD439 x q hx
private theorem cv (q : ℝ) (hq : q≤0) : ConvexOn ℝ (Ioi (0:ℝ)) (fun x => x^q) := by
  have h : DifferentiableOn ℝ (fun x : ℝ => x^q) (Ioi 0) := fun x hx =>
    (rd x q hx).differentiableAt.differentiableWithinAt
  apply MonotoneOn.convexOn_of_deriv (convex_Ioi 0) h.continuousOn (h.mono interior_subset)
  rw [isOpen_Ioi.interior_eq]
  intro x hx y hy hxy
  rw [(rd x q hx).deriv,(rd y q hy).deriv]
  exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)) hq
private theorem slope (x b t q : ℝ) (hb : 0<b) (hx : x≤b) (ht : 0<1+t*x)
    (hu : 0<1+t*b) (hq : q≤0) :
    x*b*(b*((1+t*x)^q-1)-x*((1+t*b)^q-1))≤0 := by
  have c := cv q hq
  rcases le_total 0 x with i|i
  · have l := c.2 (show (1:ℝ)∈Ioi 0 by norm_num) (show 1+t*b∈Ioi 0 from hu)
      (show 0≤(b-x)/b by exact div_nonneg (sub_nonneg.mpr hx) hb.le)
      (show 0≤x/b by positivity) (by field_simp)
    simp only [smul_eq_mul,Real.one_rpow] at l
    rw [show (b-x)/b*1+x/b*(1+t*b)=1+t*x by field_simp; ring] at l
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    field_simp at l
    rw [le_div_iff₀ (by positivity)] at l
    linarith only [l]
  have j : 0<b-x := by linarith
  have l := c.2 (show 1+t*x∈Ioi 0 from ht) (show 1+t*b∈Ioi 0 from hu)
    (show 0≤b/(b-x) by positivity) (show 0≤(-x)/(b-x) from div_nonneg (by linarith) j.le)
    (by field_simp; ring)
  simp only [smul_eq_mul] at l
  rw [show b/(b-x)*(1+t*x)+(-x)/(b-x)*(1+t*b)=1 by field_simp; ring,Real.one_rpow] at l
  apply mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg i hb.le)
  field_simp at l
  rw [le_div_iff₀ (by positivity)] at l
  linarith only [l]
private theorem intp (x b q : ℝ) (hx : -1<x) (hb : 0<b) (h : x≤b) (hq : 0≤q) (hu : q≤1) :
    b^2*((1+x)^q-1-q*x) ≤ x^2*((1+b)^q-1-q*b) := by
  let f := fun (y t : ℝ) => (1+t*y)^q-1-q*y*t
  let df := fun (y t : ℝ) => y*q*(1+t*y)^(q-1)-q*y
  let g := fun t => b^2*f x t - x^2*f b t
  have h1 (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0<1+t*x := by
    rcases le_total 0 x with k|k
    · linarith only [mul_nonneg ht.1 k]
    linarith only [hx,mul_le_mul_of_nonpos_right ht.2 k]
  have h2 (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0<1+t*b := by nlinarith [mul_nonneg ht.1 hb.le]
  have j (y t : ℝ) (ht : 0<1+t*y) : HasDerivAt (f y) (df y t) t := by
    have m := ((hasDerivAt_id' t).mul_const y).const_add 1
    have n := (((rd _ q ht).comp t m).sub_const 1).sub ((hasDerivAt_id' t).const_mul (q*y))
    convert n using 1
    unfold df
    ring
  have e (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivAt g (b^2*df x t-x^2*df b t) t :=
    ((j x t (h1 t ht)).const_mul (b^2)).sub ((j b t (h2 t ht)).const_mul (x^2))
  have v : AntitoneOn g (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t ht => (e t ht).continuousAt.continuousWithinAt)
      (fun t ht => (e t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(e t (interior_subset ht)).deriv]
    have l := slope x b t (q-1) hb h (h1 t (interior_subset ht)) (h2 t (interior_subset ht)) (by linarith)
    unfold df
    linarith only [mul_nonpos_of_nonneg_of_nonpos hq l]
  have w := v (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [g,f,one_mul,mul_one,zero_mul,add_zero,mul_zero,Real.one_rpow] at w
  linarith only [w]
private theorem four (G : ℝ → ℝ → ℝ → ℝ → ℝ)
    (rot : ∀ a b c d, G a b c d = G b c d a)
    (sw : ∀ a b c d, G a b c d = G b a c d)
    (p0 : ∀ x y z w : ℝ, 0≤x → 0≤y → 0≤z → 0≤w → 0≤G (x+y+z+w) (y+z+w) (z+w) w)
    (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) : 0≤G a b c d := by
  have sw2 (a b c d : ℝ) : G a b c d = G a c b d := by
    rw [rot a b c d, sw b c d a, ←rot a c b d]
  have h0 (a b c d : ℝ) (h1 : b≤a) (h2 : c≤b) (h3 : d≤c) (h4 : 0≤d) : 0≤G a b c d := by
    convert p0 (a-b) (b-c) (c-d) d (by linarith) (by linarith) (by linarith) h4 using 2 <;> ring
  have h1' (a b c d : ℝ) (h1 : c≤a) (h2 : b≤c) (h3 : d≤b) (h4 : 0≤d) : 0≤G a b c d := by
    rw [sw2 a b c d]
    convert p0 (a-c) (c-b) (b-d) d (by linarith) (by linarith) (by linarith) h4 using 2 <;> ring
  have h2' (a b c d : ℝ) (h1 : a≤b) (h2 : c≤a) (h3 : d≤c) (h4 : 0≤d) : 0≤G a b c d := by
    rw [sw a b c d]
    convert p0 (b-a) (a-c) (c-d) d (by linarith) (by linarith) (by linarith) h4 using 2 <;> ring
  have h3' (a b c d : ℝ) (h1 : c≤b) (h2 : a≤c) (h3 : d≤a) (h4 : 0≤d) : 0≤G a b c d := by
    rw [sw a b c d]
    rw [sw2 b a c d]
    convert p0 (b-c) (c-a) (a-d) d (by linarith) (by linarith) (by linarith) h4 using 2 <;> ring
  have h4' (a b c d : ℝ) (h1 : a≤c) (h2 : b≤a) (h3 : d≤b) (h4 : 0≤d) : 0≤G a b c d := by
    rw [sw2 a b c d]
    rw [sw a c b d]
    convert p0 (c-a) (a-b) (b-d) d (by linarith) (by linarith) (by linarith) h4 using 2 <;> ring
  have h5 (a b c d : ℝ) (h1 : b≤c) (h2 : a≤b) (h3 : d≤a) (h4 : 0≤d) : 0≤G a b c d := by
    rw [sw2 a b c d]
    rw [sw a c b d]
    rw [sw2 c a b d]
    convert p0 (c-b) (b-a) (a-d) d (by linarith) (by linarith) (by linarith) h4 using 2 <;> ring
  have aux (a b c d : ℝ) (h1 : d≤a) (h2 : d≤b) (h3 : d≤c) (h4 : 0≤d) : 0≤G a b c d := by
    rcases le_total b a with u|u
    · rcases le_total c b with v|v
      · exact h0 a b c d u v h3 h4
      rcases le_total c a with w|w
      · exact h1' a b c d w v h2 h4
      exact h4' a b c d w u h2 h4
    rcases le_total c a with v|v
    · exact h2' a b c d u v h3 h4
    rcases le_total c b with w|w
    · exact h3' a b c d w v h1 h4
    exact h5 a b c d w u h1 h4
  rcases le_total a b with ab|ab <;> rcases le_total c d with cd|cd
  · rcases le_total a c with h|h
    · rw [rot]; exact aux b c d a (by linarith) (by linarith) (by linarith) ha
    · rw [rot]; rw [rot]; rw [rot]; exact aux d a b c (by linarith) (by linarith) (by linarith) hc
  · rcases le_total a d with h|h
    · rw [rot]; exact aux b c d a (by linarith) (by linarith) (by linarith) ha
    · exact aux a b c d (by linarith) (by linarith) (by linarith) hd
  · rcases le_total b c with h|h
    · rw [rot]; rw [rot]; exact aux c d a b (by linarith) (by linarith) (by linarith) hb
    · rw [rot]; rw [rot]; rw [rot]; exact aux d a b c (by linarith) (by linarith) (by linarith) hc
  · rcases le_total b d with h|h
    · rw [rot]; rw [rot]; exact aux c d a b (by linarith) (by linarith) (by linarith) hb
    · exact aux a b c d (by linarith) (by linarith) (by linarith) hd

private noncomputable def M : ℝ := 64/27
private noncomputable def p (q s x : ℝ) :=
    x*(s^6+q*(x-s^3)*s^3-(1+q*(M-1)-4/M)/(M-1)^2*(x-s^3)^2)
private noncomputable def G (q a b c d : ℝ) :=
  let s := a+b+c+d
  4*s^9 - (p q s (64*(a*b*c))+p q s (64*(b*c*d))+p q s (64*(c*d*a))+p q s (64*(d*a*b)))
private theorem pol (q a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : a+b+c+d=4) (hq : 1/2≤q) (hq' : q≤1) :
    p q 1 (a*b*c)+p q 1 (b*c*d)+p q 1 (c*d*a)+p q 1 (d*a*b)≤4 := by
  have rot (q a b c d : ℝ) : G q a b c d=G q b c d a := by
    unfold G
    rw [show b+c+d+a=a+b+c+d by ring]
    dsimp
    ring
  have sw (q a b c d : ℝ) : G q a b c d=G q b a c d := by
    unfold G
    rw [show b+a+c+d=a+b+c+d by ring,show b*a*c=a*b*c by ring,
      show a*c*d=c*d*a by ring,show c*d*b=b*c*d by ring, show d*b*a=d*a*b by ring]
    dsimp
    ring
  have j := four (G (1/2)) (rot _) (sw _) (by intros; unfold G p M; dsimp; ring_nf; positivity)
    a b c d ha.le hb.le hc.le hd.le
  have k := four (G 1) (rot _) (sw _) (by intros; unfold G p M; dsimp; ring_nf; positivity)
    a b c d ha.le hb.le hc.le hd.le
  unfold G at j k
  rw [h] at j k
  have w := mul_nonneg (show 0≤2-2*q by linarith) j
  have v := mul_nonneg (show 0≤2*q-1 by linarith) k
  unfold p M at w v ⊢
  dsimp at w v
  linear_combination (w+v)/262144
private theorem hm : 1<M := by unfold M; norm_num
private theorem root : ∃ q : ℝ, 1/2≤q ∧ q≤1 ∧ M^q=4/M := by
  have hp : 0<M := by linarith [hm]
  have c : Continuous (fun x : ℝ => M^x) := by
    simp_rw [Real.rpow_def_of_pos hp]
    exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have w : 4/M∈Icc (M^(1/2:ℝ)) (M^(1:ℝ)) := by
    rw [← Real.sqrt_eq_rpow, Real.rpow_one]
    have j := sq_sqrt hp.le
    unfold M at *
    constructor <;> nlinarith
  obtain ⟨q,hq,e⟩ := intermediate_value_Icc (show (1:ℝ)/2≤1 by norm_num) c.continuousOn w
  exact ⟨q,hq.1,hq.2,e⟩
private theorem hermite (q x : ℝ) (hx : 0<x) (hm' : x≤M) (hq : 1/2≤q) (hq' : q≤1) (he : M^q=4/M) :
    x^(q+1) ≤ p q 1 x := by
  have l : 0<M-1 := by linarith [hm]
  have h := intp (x-1) (M-1) q (by linarith) l (by linarith) (by linarith) hq'
  rw [show 1+(x-1)=x by ring,show 1+(M-1)=M by ring,he] at h
  rw [Real.rpow_add hx,Real.rpow_one,mul_comm]
  unfold p
  apply mul_le_mul_of_nonneg_left _ hx.le
  norm_num
  apply le_of_mul_le_mul_left _ (pow_pos l 2)
  rw [mul_sub,←mul_assoc _ _ ((x-1)^2),mul_div_cancel₀ _ (pow_pos l 2).ne']
  linarith only [h]
private theorem trip (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (h : a+b+c+d=4) :
    a*b*c<M := by
  have j : 27*(a*b*c)≤(a+b+c)^3 := by
    linarith only [mul_nonneg (sq_nonneg (a+b-2*c)) (by positivity : 0≤4*a+4*b+c),
      mul_nonneg hc.le (sq_nonneg (a-b))]
  have k := pow_lt_pow_left₀ (show a+b+c<4 by linarith) (by positivity) (show (3:ℕ)≠0 by decide)
  unfold M
  linarith only [j,k]
noncomputable def F (k a b c d : ℝ) :=
  (a*b*c)^k+(b*c*d)^k+(c*d*a)^k+(d*a*b)^k
def values (k : ℝ) := {z : ℝ | ∃ a b c d : ℝ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a+b+c+d=4 ∧ F k a b c d=z}
private theorem lower (k : ℝ) (_hk : 0<k) (l : ℝ) (hl : l∈upperBounds (values k)) : M^k≤l := by
  have t : ContinuousAt (fun x : ℝ => (x^3)^k) (4/3 : ℝ) :=
    (rd ((4/3)^3) k (by norm_num)).continuousAt.comp (f:=fun x : ℝ => x^3) (x:=4/3) (continuousAt_id.pow 3)
  rw [show M=(4/3:ℝ)^3 by unfold M; norm_num]
  apply le_of_tendsto (t.continuousWithinAt (s:=Iio (4/3)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (show (0:ℝ)<4/3 by norm_num))] with x hx hx0
  change x<4/3 at hx
  change 0<x at hx0
  have hd : 0<4-3*x := by linarith
  have g : F k x x x (4-3*x)≤l := hl ⟨x,x,x,4-3*x,hx0,hx0,hx0,hd,by ring,rfl⟩
  apply le_trans _ g
  unfold F
  rw [show x^3=x*x*x by ring]
  linarith only [show 0≤(x*x*(4-3*x))^k by positivity,
    show 0≤(x*(4-3*x)*x)^k by positivity,show 0≤((4-3*x)*x*x)^k by positivity]
private theorem fold (k l a b c d : ℝ) (hk : 0<k) (h : k≤l)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (g : F l a b c d≤4) : F k a b c d≤4 := by
  have hl : 0<l := by linarith
  have w (x : ℝ) (hx : 0<x) : x^k≤1+k/l*(x^l-1) := by
    have u := rpow_one_add_le_one_add_mul_self (s:=x^l-1) (p:=k/l)
      (by linarith [Real.rpow_pos_of_pos hx l]) (by positivity) ((div_le_iff₀ hl).mpr (by linarith))
    rw [show 1+(x^l-1)=x^l by ring,← Real.rpow_mul hx.le,mul_div_cancel₀ _ hl.ne'] at u
    exact u
  unfold F at *
  linarith only [w (a*b*c) (by positivity),w (b*c*d) (by positivity),
    w (c*d*a) (by positivity),w (d*a*b) (by positivity),mul_le_mul_of_nonneg_left g (by positivity : 0≤k/l)]
private theorem allCases (k a b c d : ℝ) (hk : 0<k) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : a+b+c+d=4) : F k a b c d ≤4 ∨ F k a b c d<M^k := by
  obtain ⟨q,hq,hq',he⟩ := root
  have u := trip a b c d ha hb hc hd h
  have v := trip b c d a hb hc hd ha (by linarith)
  have w := trip c d a b hc hd ha hb (by linarith)
  have z := trip d a b c hd ha hb hc (by linarith)
  have g : F (q+1) a b c d≤4 := by
    apply le_trans _ (pol q a b c d ha hb hc hd h hq hq')
    exact add_le_add (add_le_add (add_le_add (hermite q _ (by positivity) u.le hq hq' he)
      (hermite q _ (by positivity) v.le hq hq' he)) (hermite q _ (by positivity) w.le hq hq' he))
      (hermite q _ (by positivity) z.le hq hq' he)
  rcases le_or_gt k (q+1) with i|i
  · exact Or.inl (fold k (q+1) a b c d hk i ha hb hc hd g)
  right
  have hp : 0<M := by linarith [hm]
  have m (x : ℝ) (hx : 0<x) (h : x<M) : x^k<x^(q+1)*M^(k-(q+1)) := by
    have j := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.le h (sub_pos.mpr i)) (Real.rpow_pos_of_pos hx (q+1))
    rw [←Real.rpow_add hx,show q+1+(k-(q+1))=k by ring] at j
    exact j
  have e : 4*M^(k-(q+1))=M^k := by
    have j : M^(q+1)=4 := by rw [Real.rpow_add hp,Real.rpow_one,he,div_mul_cancel₀ _ hp.ne']
    rw [← j,← Real.rpow_add hp,show q+1+(k-(q+1))=k by ring]
  unfold F at *
  linarith only [e,mul_le_mul_of_nonneg_right g (by positivity : 0≤M^(k-(q+1))),
    m _ (by positivity) u,m _ (by positivity) v,m _ (by positivity) w,m _ (by positivity) z]
theorem ex237 (k : ℝ) (hk : 0<k) :
    IsLUB (values k) (max 4 ((64/27:ℝ)^k)) ∧
    ((∃ x, IsGreatest (values k) x) ↔ (64/27:ℝ)^k ≤ 4) := by
  have low : (4:ℝ)∈values k := ⟨1,1,1,1,by norm_num [F]⟩
  have lub : IsLUB (values k) (max 4 (M^k)) := by
    constructor
    · rintro _ ⟨a,b,c,d,ha,hb,hc,hd,h,rfl⟩
      exact (allCases k a b c d hk ha hb hc hd h).elim
        (fun e => e.trans (le_max_left _ _)) (fun e => e.le.trans (le_max_right _ _))
    intro z hz
    exact max_le (hz low) (lower k hk z hz)
  refine ⟨lub,?_⟩
  change _ ↔ M^k≤4
  constructor
  · rintro ⟨x,hx,h⟩
    have l := lower k hk x h
    obtain ⟨a,b,c,d,ha,hb,hc,hd,e,rfl⟩ := hx
    exact (allCases k a b c d hk ha hb hc hd e).elim (fun w => l.trans w) (fun w => False.elim (not_lt.mpr l w))
  intro j
  rw [max_eq_left j] at lub
  exact ⟨4,low,lub.1⟩
end V2AO

#print axioms V2AO.ex237
