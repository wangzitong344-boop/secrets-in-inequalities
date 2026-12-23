import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
set_option maxHeartbeats 10000000
set_option maxRecDepth 1200
namespace V227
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

private lemma mv439 (f d : ℝ → ℝ) (der : ∀ x : ℝ,0<x → HasDerivAt f (d x) x)
    (x y : ℝ) (hx : 0<x) (hy : x<y) :
    ∃ z ∈ Set.Ioo x y, d z = (f y-f x)/(y-x) := by
  exact exists_hasDerivAt_eq_slope f d hy
    (fun z hz => (der z (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => der z (hx.trans hz.1))

noncomputable def P (L c k x : ℝ) := (x^k+x+c)/(x+L)^(k+1)
noncomputable def H (L c k x : ℝ) := L*k*x^(k-1)-x^k-k*x+L-(k+1)*c
noncomputable def J (L k x : ℝ) := L*k*(k-1)*x^(k-2)-k*x^(k-1)-k
noncomputable def I (L k x : ℝ) := k*(k-1)*x^(k-3)*(L*(k-2)-x)
private theorem rd (x k : ℝ) (hx : 0<x) :
    HasDerivAt (fun t : ℝ => t^k) (k*x^(k-1)) x := by
  convert rpowD439 x k hx using 1
  rw [Real.rpow_sub_one hx.ne'];ring
private theorem dH (L c k x : ℝ) (hx : 0<x) : HasDerivAt (H L c k) (J L k x) x := by
  have g := (((((rd x (k-1) hx).const_mul (L*k)).sub (rd x k hx)).sub
    ((hasDerivAt_id' x).const_mul k)).add_const L).sub_const ((k+1)*c)
  convert g using 1
  unfold J
  rw [show k-1-1=k-2 by ring];ring
private theorem dJ (L k x : ℝ) (hx : 0<x) : HasDerivAt (J L k) (I L k x) x := by
  have g := (((rd x (k-2) hx).const_mul (L*k*(k-1))).sub
    ((rd x (k-1) hx).const_mul k)).sub_const k
  convert g using 1
  unfold I
  rw [show k-2-1=k-3 by ring,show k-1-1=k-2 by ring,
    show x^(k-2)=x^(k-3)*x by rw [←Real.rpow_add_one hx.ne'];congr 1;ring]
  ring
private theorem dP (L c k x : ℝ) (hl : 0<L) (hx : 0<x) :
    HasDerivAt (P L c k) (H L c k x/(x+L)^(k+2)) x := by
  have p : 0<x+L := by positivity
  have d := ((((rd x k hx).add (hasDerivAt_id' x)).add_const c).mul
    ((rd (x+L) (-(k+1)) p).comp x ((hasDerivAt_id' x).add_const L)))
  have h : HasDerivAt (fun t : ℝ => (t^k+t+c)*(t+L)^(-(k+1))) (H L c k x/(x+L)^(k+2)) x := by
    convert d using 1
    simp only [Function.comp_apply]
    rw [show -(k+1)-1= -(k+2) by ring,Real.rpow_neg p.le,Real.rpow_neg p.le,
      show (x+L)^(k+2)=(x+L)^(k+1)*(x+L) by rw [←Real.rpow_add_one p.ne'];congr 1;ring]
    unfold H
    rw [Real.rpow_sub_one hx.ne']
    field_simp
    <;> ring
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  change 0<y at hy
  unfold P
  rw [Real.rpow_neg (by positivity : 0≤y+L),div_eq_mul_inv]
theorem pmv (L c k x y : ℝ) (hl : 0<L) (hk : 1≤k) (hx : 0≤x) (h : x<y) :
    ∃ z ∈ Set.Ioo x y, H L c k z/(z+L)^(k+2)=(P L c k y-P L c k x)/(y-x) := by
  apply exists_hasDerivAt_eq_slope (P L c k) (fun z=>H L c k z/(z+L)^(k+2)) h
  · intro t ht
    rcases (hx.trans ht.1).eq_or_lt with e|e
    · subst t
      have hz : ContinuousWithinAt (fun u : ℝ => u^k) (Set.Icc x y) 0 := by
        unfold ContinuousWithinAt
        simp only [Real.zero_rpow (by linarith : k≠0)]
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ)))
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact Real.rpow_nonneg (hx.trans hz.1) _
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with z hz hu
        exact Real.rpow_le_self_of_le_one (hx.trans hz.1) (le_of_lt hu) hk
      have v := (rd (0+L) (k+1) (by positivity)).comp 0 ((hasDerivAt_id' (0:ℝ)).add_const L)
      exact ((hz.add continuousWithinAt_id).add continuousWithinAt_const).div
        v.continuousAt.continuousWithinAt (by simp;positivity)
    exact (dP L c k t hl e).continuousAt.continuousWithinAt
  exact fun z hz => dP L c k z hl (hx.trans_lt hz.1)

private theorem Ji (L k x y : ℝ) (hk : 1<k) (hx : 0<x) (h : x<y)
    (v : J L k x < J L k y) : x < L*(k-2) := by
  obtain ⟨t,ht,e⟩ := mv439 _ _ (dJ L k) x y hx h
  have pt := hx.trans ht.1
  have hi : 0<I L k t := e.symm ▸ div_pos (sub_pos.mpr v) (sub_pos.mpr h)
  unfold I at hi
  have kp : 0<k := by linarith
  have kp1 : 0<k-1 := by linarith
  have u := pos_of_mul_pos_right hi (by positivity)
  linarith [ht.1]
private theorem Jd (L k x y : ℝ) (hk : 1<k) (hx : 0<x) (h : x<y)
    (v : J L k y < J L k x) : L*(k-2) < y := by
  obtain ⟨t,ht,e⟩ := mv439 _ _ (dJ L k) x y hx h
  have pt := hx.trans ht.1
  have hi : I L k t < 0 := by rw [e]; exact div_neg_of_neg_of_pos (sub_neg.mpr v) (sub_pos.mpr h)
  unfold I at hi
  have kp : 0<k := by linarith
  have kp1 : 0<k-1 := by linarith
  have u : L*(k-2)-t < 0 := by
    by_contra! hh
    exact not_lt_of_ge (mul_nonneg (by positivity) hh) hi
  linarith [ht.2]
private theorem rise (L c k x y : ℝ) (hl : 0<L) (hk : 1≤k) (hx : 0≤x) (h : x<y)
    (v : P L c k x < P L c k y) : ∃ z ∈ Set.Ioo x y, 0<H L c k z := by
  obtain ⟨z,hz,g⟩ := pmv L c k x y hl hk hx h
  have e := hx.trans_lt hz.1
  refine ⟨z,hz,?_⟩
  have r : 0<H L c k z/(z+L)^(k+2) := by rw [g];exact div_pos (sub_pos.mpr v) (sub_pos.mpr h)
  rw [div_eq_mul_inv] at r
  exact pos_of_mul_pos_left r (by positivity)
private theorem fall (L c k x y : ℝ) (hl : 0<L) (hk : 1≤k) (hx : 0≤x) (h : x<y)
    (v : P L c k y < P L c k x) : ∃ z ∈ Set.Ioo x y, H L c k z<0 := by
  obtain ⟨z,hz,g⟩ := pmv L c k x y hl hk hx h
  have e := hx.trans_lt hz.1
  refine ⟨z,hz,?_⟩
  by_contra! hh
  have r : (P L c k y-P L c k x)/(y-x)<0 := div_neg_of_neg_of_pos (sub_neg.mpr v) (sub_pos.mpr h)
  exact (not_lt_of_ge (div_nonneg hh (by positivity))) (g.trans_lt r)
theorem middle (k t : ℝ) (hk : 1<k) (ku : k≤2) (ht : 0≤t) (ht' : t≤1) :
    P 2 1 k t ≤ max (P 2 1 k 0) (P 2 1 k 1) := by
  rcases ht.eq_or_lt with e|e
  · subst t;exact le_max_left _ _
  rcases ht'.eq_or_lt with g|g
  · subst t;exact le_max_right _ _
  by_contra! u
  obtain ⟨a,ha,h1⟩ := rise 2 1 k 0 t (by norm_num) hk.le le_rfl e ((le_max_left _ _).trans_lt u)
  obtain ⟨b,hb,h2⟩ := fall 2 1 k t 1 (by norm_num) hk.le ht g ((le_max_right _ _).trans_lt u)
  obtain ⟨x,hx,i⟩ := mv439 _ _ (dH 2 1 k) a b ha.1 (ha.2.trans hb.1)
  obtain ⟨y,hy,j⟩ := mv439 _ _ (dH 2 1 k) b 1 (e.trans hb.1) hb.2
  have gx : J 2 k x < 0 := by rw [i];exact div_neg_of_neg_of_pos (by linarith) (by linarith [hx.1,hx.2])
  have gy : 0 < J 2 k y := by
    rw [j,show H 2 1 k 1=0 by unfold H;simp <;> ring]
    exact div_pos (by linarith) (by linarith [hb.2])
  have px := ha.1.trans hx.1
  linarith [Ji 2 k x y hk px (hx.2.trans hy.1) (gx.trans gy)]
theorem small (k t : ℝ) (hk : 2≤k) (ku : k≤3) (ht : 1≤t) :
    P 1 0 k t ≤ P 1 0 k 1 := by
  rcases ht.eq_or_lt with e|e
  · subst t; exact le_rfl
  by_contra! v
  obtain ⟨x,hx,u⟩ := rise 1 0 k 1 t one_pos (by linarith) zero_le_one e v
  obtain ⟨y,hy,j⟩ := mv439 _ _ (dH 1 0 k) 1 x one_pos hx.1
  have h1 : H 1 0 k 1=0 := by unfold H;simp <;> ring
  have q : J 1 k 1 ≤ 0 := by unfold J;simp;nlinarith
  have p : 0 < J 1 k y := by rw [j];exact div_pos (by linarith) (by linarith [hx.1])
  linarith [Ji 1 k 1 y (by linarith) one_pos hy.1 (q.trans_lt p)]
private theorem down (k x y : ℝ) (hk : 3<k) (hx : 1<x) (h : x<y)
    (v : J 1 k x≤0) : J 1 k y < 0 := by
  have q : 0<J 1 k 1 := by unfold J;simp;nlinarith
  have w := Jd 1 k 1 x (by linarith) one_pos hx (v.trans_lt q)
  obtain ⟨z,hz,e⟩ := mv439 _ _ (dJ 1 k) x y (by linarith) h
  have z1 := hx.trans hz.1
  have z2 : 0<z := by linarith
  have k1 : 0<k := by linarith
  have k2 : 0<k-1 := by linarith
  have neg : I 1 k z < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith [hz.1])
  rw [e] at neg
  by_contra! f
  exact not_lt_of_ge (div_nonneg (by linarith) (by linarith)) neg
theorem big (k t a : ℝ) (hk : 3<k) (ht : 1≤t) (ha : 1<a) (h : H 1 0 k a=0) :
    P 1 0 k t ≤ P 1 0 k a := by
  have h1 : H 1 0 k 1=0 := by unfold H;simp <;> ring
  by_contra! v
  rcases lt_trichotomy t a with e|e|e
  · obtain ⟨z,hz,neg⟩ := fall 1 0 k t a one_pos (by linarith) (by linarith) e v
    obtain ⟨x,hx,p⟩ := mv439 _ _ (dH 1 0 k) 1 z one_pos (ht.trans_lt hz.1)
    obtain ⟨y,hy,q⟩ := mv439 _ _ (dH 1 0 k) z a (by linarith [hz.1]) hz.2
    have u : J 1 k x≤0 := by rw [p];exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hz.1])
    have w := down k x y hk hx.1 (hx.2.trans hy.1) u
    rw [q] at w
    exact not_lt_of_ge (div_nonneg (by linarith) (by linarith [hz.2])) w
  · exact (ne_of_gt v) (congrArg _ e)
  obtain ⟨z,hz,pos⟩ := rise 1 0 k a t one_pos (by linarith) (by linarith) e v
  obtain ⟨x,hx,p⟩ := mv439 _ _ (dH 1 0 k) 1 a one_pos ha
  obtain ⟨y,hy,q⟩ := mv439 _ _ (dH 1 0 k) a z (by linarith) hz.1
  have u : J 1 k x≤0 := by rw [p,h1,h];simp
  have w := down k x y hk hx.1 (hx.2.trans hy.1) u
  rw [q] at w
  exact not_lt_of_ge (div_nonneg (by linarith) (by linarith [hz.1])) w

private theorem sep (k t a : ℝ) (hk : 3<k) (ht : 1<t) (ha : a<t)
    (hp : 1<a) (ea : H 1 0 k a=0) (et : H 1 0 k t=0) : False := by
  obtain ⟨x,hx,p⟩ := mv439 _ _ (dH 1 0 k) 1 a one_pos hp
  obtain ⟨y,hy,q⟩ := mv439 _ _ (dH 1 0 k) a t (by linarith) ha
  have u : J 1 k x≤0 := by rw [p,ea,show H 1 0 k 1=0 by unfold H;simp];simp
  have w := down k x y hk hx.1 (hx.2.trans hy.1) u
  rw [q,et,ea] at w
  simp at w
theorem uniqueRoot (k : ℝ) (hk : 3<k) : ∃! a : ℝ, 1<a ∧ H 1 0 k a=0 := by
  obtain ⟨x,hx,i⟩ := mv439 _ _ (dH 1 0 k) 1 (k-2) one_pos (by linarith)
  have p : 0<J 1 k x := by
    by_contra! v
    have q : 0<J 1 k 1 := by unfold J;simp;nlinarith
    linarith [Jd 1 k 1 x (by linarith) one_pos hx.1 (v.trans_lt q),hx.2]
  have b : 0 ≤ H 1 0 k (k-2) := by
    rw [i,show H 1 0 k 1=0 by unfold H;simp] at p
    by_contra! v
    exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) p
  have t : H 1 0 k k ≤ 0 := by
    unfold H
    rw [Real.rpow_sub_one (by linarith : k≠0),show 1*k*(k^k/k)=k^k by field_simp [show k≠0 by linarith]]
    nlinarith
  have co : ContinuousOn (H 1 0 k) (Set.Icc (k-2) k) := fun z hz =>
    (dH _ _ _ _ (by linarith [hz.1])).continuousAt.continuousWithinAt
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc' (by linarith : k-2≤k) co (show (0:ℝ)∈Set.Icc _ _ from ⟨t,b⟩)
  have hp : 1<a := by linarith [ha.1]
  refine ⟨a,⟨hp,ea⟩,?_⟩
  intro y hy
  rcases lt_trichotomy y a with l|l|l
  · exact False.elim (sep k a y hk hp l hy.1 hy.2 ea)
  · exact l
  exact False.elim (sep k y a hk hy.1 l hp ea hy.2)
private theorem tangent (x k : ℝ) (hx : 0≤x) (hk : 0≤k) (hu : k≤1) :
    x^k ≤ k*x+(1-k) := by
  have e := Real.geom_mean_le_arith_mean2_weighted hk (sub_nonneg.mpr hu) hx
    (show (0:ℝ)≤1 by norm_num) (by ring)
  simpa only [Real.one_rpow,mul_one] using e
private theorem line (x s k : ℝ) (hx : 0≤x) (hs : 0<s) (hk : 1<k) (hu : k≤2) :
    x^k ≤ x*s^(k-1)*((k-1)*(x/s)+(2-k)) := by
  have e := tangent (x/s) (k-1) (by positivity) (by linarith) (by linarith)
  rw [Real.div_rpow hx hs.le, div_le_iff₀ (by positivity)] at e
  have v : x^k=x*x^(k-1) := by
    have p := Real.rpow_add_of_nonneg hx (show (0:ℝ)≤1 by norm_num) (show 0≤k-1 by linarith)
    rwa [Real.rpow_one,show 1+(k-1)=k by ring] at p
  rw [v]
  linarith only [mul_le_mul_of_nonneg_left e hx]
private theorem average (a b c s k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hs : 0<s) (h : a+b=2*s) (v : c≤s) (hk : 1<k) (hu : k≤2) :
    a^k*(b+c)+b^k*(c+a)+c^k*(a+b) ≤ 2*s^k*(s+c)+2*c^k*s := by
  have g := mul_le_mul_of_nonneg_right (line a s k ha hs hk hu) (show 0≤b+c by positivity)
  have q := mul_le_mul_of_nonneg_right (line b s k hb hs hk hu) (show 0≤c+a by positivity)
  apply le_trans (add_le_add (add_le_add g q) (le_refl (c^k*(a+b))))
  rw [h,show s^k=s*s^(k-1) by rw [Real.rpow_sub_one hs.ne',mul_div_cancel₀ _ hs.ne']]
  have h0 : 0≤s-(k-1)*c := by nlinarith
  have w : 0 ≤ (a-s)^2*s^(k-1)*(s-(k-1)*c) := by positivity
  rw [show b=2*s-a by linarith]
  rw [show (2*s-a)/s=2-a/s by field_simp]
  have d (x : ℝ) : x/s*s=x := div_mul_cancel₀ _ hs.ne'
  generalize hd : a/s=r
  have hr : r*s=a := hd ▸ d a
  rw [←hr] at w ⊢
  apply le_of_mul_le_mul_left _ hs
  linarith only [w]

private theorem two (a b k R : ℝ) (ha : 0≤a) (hb : 0≤b) (h : a+b=3) (hk : 2≤k)
    (hr : 0≤R) (g : ∀ t:ℝ, 1≤t → (3:ℝ)^(k+1)*P 1 0 k t ≤ R) : a^k*b+b^k*a ≤ R := by
  have apt (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (hl : y≤x) (hp : x+y=3) : x^k*y+y^k*x ≤ R := by
    rcases hy.eq_or_lt with h0|h0
    · subst y;simpa [Real.zero_rpow (by linarith : k≠0)] using hr
    have f := g (x/y) ((one_le_div h0).mpr hl)
    have e : x/y+1=3/y := by rw [←hp];field_simp
    unfold P at f
    rw [e,Real.div_rpow hx hy,Real.div_rpow (by norm_num : (0:ℝ)≤3) hy,Real.rpow_add_one h0.ne'] at f
    apply le_trans (le_of_eq _) f
    field_simp
    <;> ring
  rcases le_total b a with e|e
  · exact apt a b ha hb e h
  rw [add_comm];exact apt b a hb ha e (by linarith)
private theorem high (a b c k R : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h : a+b+c=3) (hk : 2≤k) (hr : 0≤R)
    (g : ∀ t:ℝ, 1≤t → (3:ℝ)^(k+1)*P 1 0 k t ≤ R) :
    a^k*(b+c)+b^k*(c+a)+c^k*(a+b) ≤ R := by
  have split (x : ℝ) (hx : 0≤x) : x^k=x*x*x^(k-2) := by
    have e := Real.rpow_add_of_nonneg hx (by norm_num : (0:ℝ)≤2) (show 0≤k-2 by linarith)
    rw [show 2+(k-2)=k by ring,Real.rpow_two, sq] at e
    exact e
  have l (x y z : ℝ) (px : 0≤x) (py : 0≤y) (pz : 0≤z) (p : x+y+z=3) (u : y≤x) (v : z≤x) :
      x^k*(y+z)+y^k*(z+x)+z^k*(x+y)≤R := by
    apply le_trans _ (two x (y+z) k R px (by positivity) (by linarith) hk hr g)
    rw [split y py,split z pz,split (y+z) (by positivity)]
    have f : 0≤(y+z)^(k-2) := by positivity
    linarith only [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow py
       (show y≤y+z by linarith) (show 0≤k-2 by linarith)) (show 0≤y*y*(z+x) by positivity),
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow pz
       (show z≤y+z by linarith) (show 0≤k-2 by linarith)) (show 0≤z*z*(x+y) by positivity),
      mul_nonneg (show 0≤y*z*(y+z)^(k-2) by positivity) (show 0≤2*x-y-z by linarith)]
  rcases le_total a b with u|u
  · rcases le_total b c with v|v
    · linarith only [l c a b hc ha hb (by linarith) (u.trans v) v]
    linarith only [l b c a hb hc ha (by linarith) v u]
  rcases le_total a c with v|v
  · linarith only [l c a b hc ha hb (by linarith) v (u.trans v)]
  exact l a b c ha hb hc h u v
private theorem low (a b c k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h : a+b+c=3) (hk : 1<k) (hu : k≤2) :
    a^k*(b+c)+b^k*(c+a)+c^k*(a+b) ≤ max 6 ((3:ℝ)^(k+1)/2^k) := by
  have sorted (x y z : ℝ) (px : 0≤x) (py : 0≤y) (pz : 0≤z) (p : x+y+z=3) (u : z≤x) (v : z≤y) :
      x^k*(y+z)+y^k*(z+x)+z^k*(x+y) ≤ max 6 ((3:ℝ)^(k+1)/2^k) := by
    let s := (x+y)/2
    have ps : 0<s := by unfold s;linarith
    have l : x+y=2*s := by unfold s;ring
    have q : z≤s := by linarith
    apply le_trans (average x y z s k px py pz ps l q hk hu)
    have e := middle k (z/s) hk hu (by positivity) ((div_le_one ps).mpr q)
    have id : 2*s^k*(s+z)+2*z^k*s = 2*(3:ℝ)^(k+1)*P 2 1 k (z/s) := by
      unfold P
      rw [show z/s+2=3/s by apply (eq_div_iff ps.ne').mpr;rw [add_mul,div_mul_cancel₀ _ ps.ne'];linarith,
        Real.div_rpow pz ps.le,Real.div_rpow (by norm_num : (0:ℝ)≤3) ps.le,Real.rpow_add_one ps.ne']
      field_simp
      <;> ring
    rw [id]
    apply le_trans (mul_le_mul_of_nonneg_left e (by positivity))
    rw [mul_max_of_nonneg _ _ (by positivity)]
    have one : 2*(3:ℝ)^(k+1)*P 2 1 k 1=6 := by
      unfold P;rw [Real.one_rpow,show (1:ℝ)+2=3 by norm_num];field_simp <;> ring
    have zero : 2*(3:ℝ)^(k+1)*P 2 1 k 0=(3:ℝ)^(k+1)/2^k := by
      unfold P
      rw [Real.zero_rpow (by linarith : k≠0),zero_add,zero_add,zero_add,Real.rpow_add_one (by norm_num : (2:ℝ)≠0)]
      field_simp
      ring
    rw [one,zero,max_comm]
  rcases le_total a b with u|u
  · rcases le_total a c with v|v
    · linarith only [sorted b c a hb hc ha (by linarith) u v]
    exact sorted a b c ha hb hc h v (v.trans u)
  rcases le_total b c with v|v
  · linarith only [sorted c a b hc ha hb (by linarith) v u]
  exact sorted a b c ha hb hc h (v.trans u) v
theorem ex227a (a b c k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h : a+b+c=3) (hk : 0<k) (hu : k≤3) :
    a^k*(b+c)+b^k*(c+a)+c^k*(a+b) ≤ max 6 ((3:ℝ)^(k+1)/2^k) := by
  rcases le_or_gt k 1 with v|v
  · apply le_trans _ (le_max_left _ _)
    have l : a*(b+c)+b*(c+a)+c*(a+b)≤6 := by
      linarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a),
        show (a+b+c)^2=9 by rw [h]; norm_num]
    have m : (1-k)*(a+b+c)= (1-k)*3 := by rw [h]
    linarith only [mul_le_mul_of_nonneg_right (tangent a k ha hk.le v) (show 0≤b+c by positivity),
      mul_le_mul_of_nonneg_right (tangent b k hb hk.le v) (show 0≤c+a by positivity),
      mul_le_mul_of_nonneg_right (tangent c k hc hk.le v) (show 0≤a+b by positivity),
      mul_le_mul_of_nonneg_left l hk.le,m]
  rcases le_total k 2 with w|w
  · exact low a b c k ha hb hc h v w
  apply high a b c k _ ha hb hc h w (le_max_of_le_left (by norm_num))
  intro t ht
  apply le_trans (mul_le_mul_of_nonneg_left (small k t w hu ht) (by positivity))
  apply le_trans _ (le_max_right _ _)
  apply le_of_eq
  unfold P
  rw [Real.one_rpow,add_zero,show (1:ℝ)+1=2 by norm_num,Real.rpow_add_one (by norm_num : (2:ℝ)≠0)]
  field_simp
  ring
theorem ex227b (a b c k r : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h : a+b+c=3) (hk : 3<k) (hr : 1<r) (he : r^k-k*r^(k-1)+k*r-1=0) :
    a^k*(b+c)+b^k*(c+a)+c^k*(a+b) ≤
      max ((3:ℝ)^(k+1)/2^k) ((3:ℝ)^(k+1)*(r^k+r)/(r+1)^(k+1)) := by
  apply high a b c k _ ha hb hc h (by linarith) (le_max_of_le_left (by positivity))
  intro t ht
  have e : H 1 0 k r=0 := by unfold H;linarith
  apply le_trans (mul_le_mul_of_nonneg_left (big k t r hk ht hr e) (by positivity))
  apply le_trans _ (le_max_right _ _)
  unfold P
  rw [add_zero,mul_div_assoc]


end V227

#print axioms V227.pmv
#print axioms V227.middle
#print axioms V227.small
#print axioms V227.big
#print axioms V227.uniqueRoot
#print axioms V227.ex227a
#print axioms V227.ex227b
