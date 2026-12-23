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
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
namespace VLast16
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

noncomputable section
private theorem rpD (x q : ℝ) (hx : 0<x) :
    HasDerivAt (fun t : ℝ => t^q) (q*x^(q-1)) x := by
  convert rpowD439 x q hx using 1
  rw [Real.rpow_sub_one hx.ne'];ring

private theorem tangent (x y q : ℝ) (hx : 0<x) (hy : 0<y) (hne : x≠y) (hq : q<1) :
    ∃ s : ℝ, s < x^(q-1)*(y-x) ∧ y^q-x^q=q*s := by
  have mv (a b : ℝ) (ha : 0<a) (hab : a<b) :
      ∃ z ∈ Set.Ioo a b, q*z^(q-1)=(b^q-a^q)/(b-a) := by
    exact exists_hasDerivAt_eq_slope (fun t : ℝ => t^q) (fun z => q*z^(q-1)) hab
      (fun u hu => (rpD _ _ (ha.trans_le hu.1)).continuousAt.continuousWithinAt)
      (fun u hu => rpD _ _ (ha.trans hu.1))
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨z,hz,hz'⟩ := mv x y hx h
    rw [eq_div_iff (sub_pos.mpr h).ne'] at hz'
    exact ⟨z^(q-1)*(y-x),
      mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_neg hx hz.1 (by linarith)) (sub_pos.mpr h),
      by linarith only [hz']⟩
  · obtain ⟨z,hz,hz'⟩ := mv y x hy h
    rw [eq_div_iff (sub_pos.mpr h).ne'] at hz'
    exact ⟨z^(q-1)*(y-x),mul_lt_mul_of_neg_right
      (Real.rpow_lt_rpow_of_neg (hy.trans hz.1) hz.2 (by linarith)) (sub_neg.mpr h),
      by linarith only [hz']⟩

private theorem low (x y q : ℝ) (hx : 0<x) (hy : 0<y) (h : x≠y) (hq : q<0) :
    x^q+q*x^(q-1)*(y-x) < y^q := by
  obtain ⟨s,hs,he⟩ := tangent x y q hx hy h (by linarith)
  linarith only [mul_lt_mul_of_neg_left hs hq,he]

private theorem high (x y q : ℝ) (hx : 0<x) (hy : 0<y) (h : x≠y) (hq : 0<q) (hq' : q<1) :
    y^q < x^q+q*x^(q-1)*(y-x) := by
  obtain ⟨s,hs,he⟩ := tangent x y q hx hy h hq'
  linarith only [mul_lt_mul_of_pos_left hs hq,he]

private theorem chord (x y z q A B : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hxy : y≠x) (hyz : y≠z) (hq : q<0) (hA : 0<A) (hB : 0<B)
    (h : A*(x-y)+B*(z-y)=0) : (A+B)*y^q < A*x^q+B*z^q := by
  linarith only [mul_lt_mul_of_pos_left (low y x q hy hx hxy hq) hA,
    mul_lt_mul_of_pos_left (low y z q hy hz hyz hq) hB,
    congrArg (fun w : ℝ => q*y^(q-1)*w) h]

def g (r a t : ℝ) := a*(a+t)^(-r)+t*(1-a)^(-r)+(1-t)^(1-r)-a*(1-t)^(-r)
def D (r a t : ℝ) := (1-a)^(-r)-(1-r)*(1-t)^(-r)-
    r*a*((a+t)^(-r-1)+(1-t)^(-r-1))

private theorem gDeriv (r a t : ℝ) (ha : 0<a) (ht : 0≤t) (ht1 : t<1) :
    HasDerivAt (g r a) (D r a t) t := by
  have h1 := (rpD (a+t) (-r) (by positivity)).comp t ((hasDerivAt_id' t).const_add a)
  have h2 := (hasDerivAt_id' t).mul_const ((1-a)^(-r))
  have h3 := (rpD (1-t) (1-r) (by linarith)).comp t ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t))
  have h4 := (rpD (1-t) (-r) (by linarith)).comp t ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t))
  convert ((((h1.const_mul a).add h2).add h3).sub (h4.const_mul a)) using 1
  dsimp [D]
  rw [show 1-r-1= -r by ring]
  ring

private theorem Dright (r a m : ℝ) (hr : 0<r) (ha : 0<a) (hm : 0<m) (he : a+2*m=1) :
    0 ≤ D r a m := by
  have h1 : 0<1-m := by linarith
  have h2 : 0<1-a := by linarith
  have hh : (1-m)^(-r)+(-r)*(1-m)^(-r-1)*((1-a)-(1-m)) ≤ (1-a)^(-r) := by
    by_cases h : 1-m=1-a
    · rw [h];simp
    exact (low _ _ _ h1 h2 h (by linarith)).le
  have hj : (1-m)^(-r)=(1-m)*(1-m)^(-r-1) := by
    rw [Real.rpow_sub_one h1.ne'];field_simp
  dsimp [D]
  rw [show a+m=1-m by linarith]
  linarith only [hh,congrArg (fun w : ℝ => r*w) hj,congrArg (fun w : ℝ => r*(1-m)^(-r-1)*w) he]

private theorem bridge (r a x y z : ℝ) (hr : 0<r) (hr1 : r<1) (ha : 0<a)
    (hx : 0<x) (hxy : x<y) (hyz : y<z) (hz : z<1)
    (h1 : 0 ≤ D r a x) (h2 : 0 ≤ D r a z) : 0 < D r a y := by
  let A := z-y
  let B := y-x
  have hA : 0<A := sub_pos.mpr hyz
  have hB : 0<B := sub_pos.mpr hxy
  have h3 := chord (1-x) (1-y) (1-z) (-r) A B (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) hA hB (by dsimp [A,B];ring)
  have h4 := chord (1-x) (1-y) (1-z) (-r-1) A B (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) hA hB (by dsimp [A,B];ring)
  have h5 := chord (a+x) (a+y) (a+z) (-r-1) A B (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) hA hB (by dsimp [A,B];ring)
  apply pos_of_mul_pos_right _ (show 0 ≤ A+B by positivity)
  dsimp [D] at h1 h2 ⊢
  linarith only [mul_lt_mul_of_pos_left h3 (sub_pos.mpr hr1),
    mul_lt_mul_of_pos_left h4 (mul_pos hr ha),mul_lt_mul_of_pos_left h5 (mul_pos hr ha),
    mul_nonneg hA.le h1,mul_nonneg hB.le h2]

private theorem endpoint (r a b m : ℝ) (hr : 0<r) (hr1 : r<1) (ha : 0<a)
    (hb : 0<b) (hm : b<m) (he : a+2*m=1) : g r a b < max (g r a 0) (g r a m) := by
  have mv (x y : ℝ) (hx : 0≤x) (hy : y≤m) (hxy : x<y) :
      ∃ t ∈ Set.Ioo x y, D r a t=(g r a y-g r a x)/(y-x) := by
    exact exists_hasDerivAt_eq_slope (g r a) (D r a) hxy
      (fun u hu => (gDeriv r a u ha (hx.trans hu.1) (by linarith [hu.2])).continuousAt.continuousWithinAt)
      (fun u hu => gDeriv r a u ha (hx.trans hu.1.le) (by linarith [hu.2]))
  obtain ⟨x,hx,d1⟩ := mv 0 b le_rfl hm.le hb
  obtain ⟨y,hy,d2⟩ := mv b m hb.le le_rfl hm
  by_contra! hn
  obtain ⟨h1,h2⟩ := max_le_iff.mp hn
  have h3 : 0≤D r a x := by rw [d1]; exact div_nonneg (sub_nonneg.mpr h1) (by linarith)
  have h4 := bridge r a x y m hr hr1 ha hx.1 (hx.2.trans hy.1) hy.2 (by linarith)
    h3 (Dright r a m hr ha (hb.trans hm) he)
  rw [d2] at h4
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h2) (by linarith))) h4

def A (k : ℝ) := (3/2:ℝ)^(1/k)
def B (k : ℝ) := 1+(k-1)^(k-1)/k^k
def V (k : ℝ) := ((k-1)/k)^k

private theorem peak (k : ℝ) (hk : 1<k) :
    0<V k ∧ V k<1 ∧ (1-1/k)*(V k)^(1-1/k-1)=1 ∧
      1+(V k)^(1-1/k)-V k=B k := by
  have hk0 : 0<k := by linarith
  have ht : 0<(k-1)/k := div_pos (by linarith) hk0
  have ht1 : (k-1)/k<1 := by rw [div_lt_iff₀ hk0];linarith
  have he : 1-1/k = (k-1)/k := by field_simp
  dsimp [V,B]
  refine ⟨by positivity,Real.rpow_lt_one ht.le ht1 hk0,?_,?_⟩
  · rw [← Real.rpow_mul ht.le,show k*(1-1/k-1)= -1 by field_simp,Real.rpow_neg_one,he,
      mul_inv_cancel₀ ht.ne']
  · rw [← Real.rpow_mul ht.le,show k*(1-1/k)=k-1 by field_simp,
      Real.rpow_sub_one ht.ne',Real.div_rpow (show 0≤k-1 by linarith) hk0.le,
      Real.rpow_sub_one (show k-1≠0 by linarith)]
    have hkm : 0<k-1 := by linarith
    field_simp
    ring

private theorem edge (k a : ℝ) (hk : 1<k) (ha : 0<a) :
    1+a^(1-1/k)-a ≤ B k ∧ (1+a^(1-1/k)-a=B k ↔ a=V k) := by
  obtain ⟨hp,_,hd,he⟩ := peak k hk
  have hk0 : 0<k := by linarith
  by_cases h : V k=a
  · rw [← h,he];simp
  have hp' : 0 < 1-1/k := by rw [sub_pos,div_lt_iff₀ hk0];linarith
  have ht := high _ _ (1-1/k) hp ha h hp' (sub_lt_self _ (by positivity))
  rw [hd] at ht
  have hh : 1+a^(1-1/k)-a < B k := by linarith only [ht,he]
  exact ⟨hh.le,iff_of_false hh.ne (Ne.symm h)⟩

private theorem center (k m : ℝ) (hk : 1<k) (hm : 0<m) (hm1 : m<1) :
    (1-m)^(1-1/k)+(2*m)^(1-1/k)/2 ≤ A k ∧
    ((1-m)^(1-1/k)+(2*m)^(1-1/k)/2 = A k ↔ m=1/3) := by
  have hk0 : 0<k := by linarith
  have hp : 0 < 1-1/k := by rw [sub_pos,div_lt_iff₀ hk0];linarith
  have hp1 : 1-1/k<1 := sub_lt_self _ (by positivity)
  have he : (2/3:ℝ)^(1-1/k)+(2/3:ℝ)^(1-1/k)/2=A k := by
    dsimp [A]
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2/3),Real.rpow_one,
      show (3/2:ℝ)=(2/3:ℝ)⁻¹ by norm_num,Real.inv_rpow (by norm_num)]
    ring
  by_cases h : m=1/3
  · rw [h,show (1:ℝ)-1/3=2/3 by norm_num,show (2:ℝ)*(1/3)=2/3 by norm_num,he];simp
  have h1 := high (2/3) (1-m) (1-1/k) (by norm_num) (by linarith) (by intro e; apply h;linarith) hp hp1
  have h2 := high (2/3) (2*m) (1-1/k) (by norm_num) (by positivity) (by intro e; apply h;linarith) hp hp1
  have hh : (1-m)^(1-1/k)+(2*m)^(1-1/k)/2 < A k := by linarith only [h1,h2,he]
  exact ⟨hh.le,iff_of_false hh.ne h⟩

def L (k a b c : ℝ) :=
  a/(a+b)^(1/k)+b/(b+c)^(1/k)+c/(c+a)^(1/k)

def Equal (k a b c : ℝ) :=
  (a=b ∧ b=c ∧ B k ≤ A k) ∨
  (A k ≤ B k ∧ ((b=0 ∧ a=V k) ∨ (c=0 ∧ b=V k) ∨ (a=0 ∧ c=V k)))

private def Done (k a b c : ℝ) :=
  L k a b c ≤ max (A k) (B k) ∧ (L k a b c=max (A k) (B k) ↔ Equal k a b c)

private theorem rot (k a b c : ℝ) (h : Done k b c a) : Done k a b c := by
  have he : L k a b c=L k b c a := by dsimp [L];ring
  have hq : Equal k a b c ↔ Equal k b c a := by
    dsimp [Equal]
    constructor
    · rintro (⟨rfl,rfl,h1⟩|⟨h1,h2|h2|h2⟩)
      · exact Or.inl ⟨rfl,rfl,h1⟩
      · exact Or.inr ⟨h1,Or.inr (Or.inr h2)⟩
      · exact Or.inr ⟨h1,Or.inl h2⟩
      · exact Or.inr ⟨h1,Or.inr (Or.inl h2)⟩
    · rintro (⟨rfl,rfl,h1⟩|⟨h1,h2|h2|h2⟩)
      · exact Or.inl ⟨rfl,rfl,h1⟩
      · exact Or.inr ⟨h1,Or.inr (Or.inl h2)⟩
      · exact Or.inr ⟨h1,Or.inr (Or.inr h2)⟩
      · exact Or.inr ⟨h1,Or.inl h2⟩
  dsimp [Done] at *
  rwa [he,hq]

private theorem zeroCase (k a c : ℝ) (hk : 1<k) (ha : 0<a) (hc : 0<c)
    (hs : a+c=1) : Done k a 0 c := by
  have he : L k a 0 c = 1+a^(1-1/k)-a := by
    dsimp [L]
    rw [show c+a=1 by linarith,Real.one_rpow,Real.rpow_sub ha,Real.rpow_one]
    simp
    linarith only [hs]
  obtain ⟨hu,heq⟩ := edge k a hk ha
  dsimp [Done,Equal]
  rw [he]
  simp only [ha.ne',hc.ne',false_and,or_false,true_and,false_or]
  refine ⟨hu.trans (le_max_right _ _),?_⟩
  constructor
  · intro h
    have h1 := (le_max_left (A k) (B k)).trans (h.ge.trans hu)
    rw [max_eq_right h1] at h
    exact ⟨h1,heq.mp h⟩
  · rintro ⟨h1,h2⟩
    rw [max_eq_right h1,heq]
    exact h2

private theorem positiveCase (k a b c : ℝ) (hk : 1<k) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hbc : b≤c) (hs : a+b+c=1) : Done k a b c := by
  let r := 1/k
  have hk0 : 0<k := by linarith
  have hr : 0<r := by dsimp [r]; positivity
  have hr1 : r<1 := by dsimp [r];rw [div_lt_iff₀ hk0];linarith
  let m := (b+c)/2
  have hm : 0<m := by dsimp [m]; positivity
  have he : a+2*m=1 := by dsimp [m];linarith
  have hm1 : m<1 := by linarith
  have hL : L k a b c = g r a b := by
    have h1 : 0<1-b := by linarith
    dsimp [L,g,r]
    rw [show b+c=1-a by linarith,show c+a=1-b by linarith,Real.rpow_sub h1,Real.rpow_one,
      Real.rpow_neg (by positivity : 0≤a+b),Real.rpow_neg (by linarith : 0≤1-a),Real.rpow_neg h1.le,
      show c=1-b-a by linarith]
    ring
  have hg0 : g r a 0 ≤ B k := by
    have he0 : g r a 0=1+a^(1-1/k)-a := by
      dsimp [g,r]
      rw [Real.rpow_sub ha,Real.rpow_one,add_zero,sub_zero,Real.one_rpow,Real.one_rpow,
        Real.rpow_neg ha.le]; ring
    rw [he0]
    exact (edge k a hk ha).1
  have hgm : g r a m ≤ A k ∧ (g r a m=A k ↔ m=1/3) := by
    have hem : g r a m=(1-m)^(1-1/k)+(2*m)^(1-1/k)/2 := by
      dsimp [g,r]
      rw [show a+m=1-m by linarith,show 1-a=2*m by linarith,
        Real.rpow_sub (show 0<2*m by positivity),Real.rpow_one,Real.rpow_neg (show 0≤2*m by positivity)]
      ring
    rw [hem]
    exact center k m hk hm hm1
  dsimp [Done,Equal]
  rw [hL]
  simp only [ha.ne',hb.ne',hc.ne',false_and,or_false,and_false]
  rcases hbc.eq_or_lt with h|h
  · have hbm : b=m := by dsimp [m];linarith
    rw [hbm]
    refine ⟨hgm.1.trans (le_max_left _ _),?_⟩
    constructor
    · intro h'
      have h1 := (le_max_right (A k) (B k)).trans (h'.ge.trans hgm.1)
      rw [max_eq_left h1] at h'
      have h2 := hgm.2.mp h'
      exact ⟨by linarith,by linarith,h1⟩
    · rintro ⟨h1,h2,h3⟩
      rw [max_eq_left h3,hgm.2];linarith
  · have hlt := (endpoint r a b m hr hr1 ha hb (by dsimp [m];linarith) he).trans_le
      (max_le (hg0.trans (le_max_right (A k) _)) (hgm.1.trans (le_max_left _ (B k))))
    exact ⟨hlt.le,iff_of_false hlt.ne (fun h1 => h.ne h1.2.1)⟩

private theorem normalized (k a b c : ℝ) (hk : 1<k) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h1 : 0<a+b) (h2 : 0<b+c) (h3 : 0<c+a) (h : a+b+c=1) : Done k a b c := by
  rcases ha.eq_or_lt with e|a'
  · subst a
    exact rot _ _ _ _ (rot _ _ _ _ (zeroCase k c b hk (by linarith) (by linarith) (by linarith)))
  rcases hb.eq_or_lt with e|b'
  · subst b
    exact zeroCase k a c hk a' (by linarith) (by linarith)
  rcases hc.eq_or_lt with e|c'
  · subst c
    exact rot _ _ _ _ (zeroCase k b a hk b' a' (by linarith))
  rcases le_total b c with i|i
  · exact positiveCase _ _ _ _ hk a' b' c' i h
  rcases le_total c a with j|j
  · exact rot _ _ _ _ (positiveCase _ _ _ _ hk b' c' a' j (by linarith))
  exact rot _ _ _ _ (rot _ _ _ _ (positiveCase _ _ _ _ hk c' a' b' (j.trans i) (by linarith)))

private theorem transfer (k a b c : ℝ) (hk : 1<k) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h1 : 0<a+b) (h2 : 0<b+c) (h3 : 0<c+a) :
    L k a b c ≤ max (A k) (B k)*(a+b+c)^((k-1)/k) ∧
    (L k a b c=max (A k) (B k)*(a+b+c)^((k-1)/k) ↔
      Equal k (a/(a+b+c)) (b/(a+b+c)) (c/(a+b+c))) := by
  let s := a+b+c
  have hs : 0<s := add_pos_of_pos_of_nonneg h1 hc
  have hk0 : 0<k := by linarith
  have aux (x y : ℝ) (h : 0<x+y) :
      (x/s)/(x/s+y/s)^(1/k) = (x/(x+y)^(1/k))/s^((k-1)/k) := by
    rw [← add_div,Real.div_rpow h.le hs.le,
      show (k-1)/k=1-1/k by field_simp,Real.rpow_sub hs,Real.rpow_one]
    ring
  have hn := normalized k (a/s) (b/s) (c/s) hk (by positivity) (by positivity) (by positivity)
    (by rw [← add_div]; positivity) (by rw [← add_div]; positivity)
    (by rw [← add_div]; positivity) (by rw [← add_div,← add_div]; exact div_self hs.ne')
  have he : L k (a/s) (b/s) (c/s) = L k a b c / s^((k-1)/k) := by
    dsimp [L]
    rw [aux a b h1,aux b c h2,aux c a h3,← add_div,← add_div]
  dsimp [Done] at hn
  rw [he,div_le_iff₀ (by positivity),div_eq_iff (by positivity)] at hn
  exact hn

theorem ex229 (k a b c : ℝ) (hk : 1<k) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h1 : 0<a+b) (h2 : 0<b+c) (h3 : 0<c+a) :
    a/(a+b)^(1/k)+b/(b+c)^(1/k)+c/(c+a)^(1/k) ≤
      max ((3/2:ℝ)^(1/k)) (1+(k-1)^(k-1)/k^k)*(a+b+c)^((k-1)/k) :=
  (transfer k a b c hk ha hb hc h1 h2 h3).1

theorem ex229_eq (k a b c : ℝ) (hk : 1<k) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h1 : 0<a+b) (h2 : 0<b+c) (h3 : 0<c+a) :
    a/(a+b)^(1/k)+b/(b+c)^(1/k)+c/(c+a)^(1/k) =
      max (A k) (B k)*(a+b+c)^((k-1)/k) ↔
    (a=b ∧ b=c ∧ B k ≤ A k) ∨
    (A k ≤ B k ∧ ((b=0 ∧ a=V k*(a+b+c)) ∨ (c=0 ∧ b=V k*(a+b+c)) ∨
      (a=0 ∧ c=V k*(a+b+c)))) := by
  have h := (transfer k a b c hk ha hb hc h1 h2 h3).2
  have hs : a+b+c ≠ 0 := (add_pos_of_pos_of_nonneg h1 hc).ne'
  dsimp [L,Equal] at h
  simp only [div_left_inj' hs,div_eq_zero_iff,hs,or_false,div_eq_iff hs,zero_mul] at h
  exact h

theorem ex229_attain (k : ℝ) (hk : 1<k) :
    ∃ a b c : ℝ, 0≤a ∧ 0≤b ∧ 0≤c ∧ 0<a+b ∧ 0<b+c ∧ 0<c+a ∧
      a+b+c=1 ∧ L k a b c = max (A k) (B k) := by
  rcases le_total (B k) (A k) with h|h
  · refine ⟨1/3,1/3,1/3,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
      by norm_num,?_⟩
    have he := normalized k (1/3) (1/3) (1/3) hk (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact he.2.mpr (Or.inl ⟨rfl,rfl,h⟩)
  · obtain ⟨hp,hp1,_⟩ := peak k hk
    refine ⟨V k,0,1-V k,hp.le,le_rfl,by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
    have he := zeroCase k (V k) (1-V k) hk hp (by linarith) (by linarith)
    exact he.2.mpr (Or.inr ⟨h,Or.inl ⟨rfl,rfl⟩⟩)

theorem ex229_note (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h1 : 0<a+b) (h2 : 0<b+c) (h3 : 0<c+a) :
    a/√(a+b)+b/√(b+c)+c/√(c+a) ≤ 5/4*√(a+b+c) := by
  have hu := (transfer 2 a b c (by norm_num) ha hb hc h1 h2 h3).1
  have hB : B 2=5/4 := by dsimp [B]; norm_num [Real.rpow_two]
  have hA : A 2≤5/4 := by
    dsimp [A]
    rw [← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_iff.mpr
    norm_num
  dsimp [L] at hu
  rwa [hB,max_eq_right hA,show ((2:ℝ)-1)/2=1/2 by norm_num,
    ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at hu

end
end VLast16

#print axioms VLast16.ex229
#print axioms VLast16.ex229_eq
#print axioms VLast16.ex229_attain
#print axioms VLast16.ex229_note
