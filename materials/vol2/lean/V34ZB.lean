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

private lemma invD439 (u k : ℝ) (hu : 0<u) :
    HasDerivAt (fun t : ℝ => 1/t^k) (-k/(u*u^k)) u := by
  have d : HasDerivAt (fun t : ℝ => t^(-k)) (-k/(u*u^k)) u := by
    convert rpowD439 u (-k) hu using 1
    rw [Real.rpow_neg hu.le]
    ring
  apply d.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with x hx
  rw [Real.rpow_neg (le_of_lt (show 0<x from hx)),one_div]

private lemma powD439 (n : ℕ) (u : ℝ) (hu : 0<u) :
    HasDerivAt (fun t : ℝ => t^n) ((n:ℝ)*u^n/u) u := by
  simpa only [Real.rpow_natCast] using rpowD439 u (n:ℝ) hu

private lemma ipowD439 (n : ℕ) (u : ℝ) (hu : 0<u) :
    HasDerivAt (fun t : ℝ => 1/t^n) (-(n:ℝ)/(u*u^n)) u := by
  simpa only [Real.rpow_natCast] using invD439 u (n:ℝ) hu

private noncomputable def H439 (m : ℕ) (a k x : ℝ) :=
  a*((m:ℝ)-k)*x^(m+1)+(m+1:ℝ)*a^2*x^m-k*(m+1)*x+a-a*m*k

private lemma Hmono439 (m : ℕ) (a k u v : ℝ) (ha : 0<a) (ha1 : a≤1)
    (hk : 1≤k) (hkm : k≤m) (hu : 1<u) (hv : u<v) (hu' : 0<H439 m a k u) :
    0<H439 m a k v := by
  have up : 0<u := by linarith
  have pow (n : ℕ) : (u^n-1)*(v-1)≤(v^n-1)*(u-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ]
      have e := mul_le_mul_of_nonneg_left ih up.le
      have r := mul_le_mul_of_nonneg_right hv.le (show 0≤(v^n-1)*(u-1) from
        mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by linarith))) (by linarith))
      linarith only [e,r]
  have init : H439 m a k 1≤0 := by
    have z : a-k≤0 := by linarith
    have t := mul_nonpos_of_nonneg_of_nonpos (show 0≤((m:ℝ)+1)*(a+1) by positivity) z
    simp only [H439,one_pow]
    linarith only [t]
  have q := mul_le_mul_of_nonneg_left (pow (m+1)) (show 0≤a*((m:ℝ)-k) from mul_nonneg ha.le
    (sub_nonneg.mpr hkm))
  have r := mul_le_mul_of_nonneg_left (pow m) (show 0≤((m:ℝ)+1)*a^2 by positivity)
  have t := mul_nonpos_of_nonpos_of_nonneg init (sub_nonneg.mpr hv.le)
  have z := mul_pos hu' (show 0<v-1 by linarith)
  apply pos_of_mul_pos_left _ (show 0≤u-1 by linarith)
  simp only [H439,one_pow] at t z ⊢
  linarith only [q,r,t,z]

private noncomputable def G439 (m : ℕ) (a k x : ℝ) :=
  (1-m*k)*Real.log x+(k+1)*Real.log (a*x^m+1)-(k+1)*Real.log (a+x)

private lemma GD439 (m : ℕ) (a k x : ℝ) (ha : 0<a) (hx : 0<x) :
    HasDerivAt (G439 m a k) (H439 m a k x/(x*(a*x^m+1)*(a+x))) x := by
  have d1 := (logDeriv37 (a*x^m+1) (by positivity)).comp x
    (((powD439 m x hx).const_mul a).add (hasDerivAt_const x (1:ℝ)))
  have d2 := (logDeriv37 (a+x) (by positivity)).comp x
    ((hasDerivAt_const x a).add (hasDerivAt_id' x))
  convert ((((logDeriv37 x hx).const_mul (1-m*k)).add (d1.const_mul (k+1))).sub
    (d2.const_mul (k+1))) using 1
  dsimp [H439]
  rw [pow_succ x m]
  field_simp
  ring

private noncomputable def F439 (m : ℕ) (a k x : ℝ) :=
  m*(1/(a+x)^k)+1/(a+1/x^m)^k
private noncomputable def P439 (m : ℕ) (a k x : ℝ) :=
  x*x^m*(a+1/x^m)*(a+1/x^m)^k
private noncomputable def Q439 (a k x : ℝ) := (a+x)*(a+x)^k

private lemma FD439 (m : ℕ) (a k x : ℝ) (ha : 0<a) (hx : 0<x) :
    HasDerivAt (F439 m a k) ((m:ℝ)*k*(1/P439 m a k x-1/Q439 a k x)) x := by
  have d1 := (invD439 (a+1/x^m) k (by positivity)).comp x
    ((hasDerivAt_const x a).add (ipowD439 m x hx))
  have d2 := (invD439 (a+x) k (by positivity)).comp x
    ((hasDerivAt_const x a).add (hasDerivAt_id' x))
  convert ((d2.const_mul (m:ℝ)).add d1) using 1
  dsimp [P439,Q439]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private lemma PQ439 (m : ℕ) (a k x : ℝ) (ha : 0<a) (hx : 0<x) :
    G439 m a k x=Real.log (P439 m a k x)-Real.log (Q439 a k x) := by
  have t : 0<a+1/x^m := by positivity
  have t' : Real.log (a+1/x^m)=Real.log (a*x^m+1)-(m:ℝ)*Real.log x := by
    rw [show a+1/x^m=(a*x^m+1)/x^m by field_simp,Real.log_div (by positivity) (by positivity),
      Real.log_pow]
  unfold P439 Q439 G439
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) t.ne',
    Real.log_mul hx.ne' (by positivity),Real.log_pow,Real.log_rpow t,
    Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity),t']
  ring

private lemma mv439 (f d : ℝ → ℝ) (der : ∀ x : ℝ,0<x → HasDerivAt f (d x) x)
    (x y : ℝ) (hx : 0<x) (hy : x<y) :
    ∃ z ∈ Set.Ioo x y, d z = (f y-f x)/(y-x) := by
  exact exists_hasDerivAt_eq_slope f d hy
    (fun z hz => (der z (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => der z (hx.trans hz.1))

private lemma turn439 (m : ℕ) (a k u v : ℝ) (ha : 0<a) (ha1 : a≤1)
    (hk : 1≤k) (hkm : k≤m) (hu : 1<u) (hv : u<v)
    (d : F439 m a k u < F439 m a k 1) (e : F439 m a k u < F439 m a k v) : False := by
  have up : 0<u := by linarith
  have mp : (0:ℝ)<m := by linarith
  have kp : 0<k := by linarith
  let F := F439 m a k
  let G := G439 m a k
  let D := fun x => (m:ℝ)*k*(1/P439 m a k x-1/Q439 a k x)
  let E := fun x => H439 m a k x/(x*(a*x^m+1)*(a+x))
  have df (x : ℝ) (hx : 0<x) := FD439 m a k x ha hx
  have dg (x : ℝ) (hx : 0<x) := GD439 m a k x ha hx
  obtain ⟨b,hb,db⟩ := mv439 F D df 1 u (by norm_num) hu
  obtain ⟨c,hc,dc⟩ := mv439 F D df u v up hv
  have bp : 0<b := by linarith [hb.1]
  have cp : 0<c := by linarith [hc.1]
  have bc := hb.2.trans hc.1
  have z0 : G 1=0 := by simp [G,G439]
  have b1 : 0<G b := by
    have z : D b<0 := db.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr d) (by linarith))
    have p : 0<P439 m a k b := by dsimp [P439];positivity
    have q : 0<Q439 a k b := by dsimp [Q439];positivity
    dsimp [D] at z
    have t := neg_of_mul_neg_right z (show 0≤(m:ℝ)*k by positivity)
    have w := sub_neg.mp t
    rw [div_lt_div_iff₀ p q] at w
    dsimp [G]
    rw [PQ439 m a k b ha bp,sub_pos,Real.log_lt_log_iff q p]
    linarith
  have c1 : G c<0 := by
    have z : 0<D c := by rw [dc];exact div_pos (sub_pos.mpr e) (sub_pos.mpr hv)
    have p : 0<P439 m a k c := by dsimp [P439];positivity
    have q : 0<Q439 a k c := by dsimp [Q439];positivity
    dsimp [D] at z
    have t := pos_of_mul_pos_right z (show 0≤(m:ℝ)*k by positivity)
    have w := sub_pos.mp t
    rw [div_lt_div_iff₀ q p] at w
    dsimp [G]
    rw [PQ439 m a k c ha cp,sub_neg,Real.log_lt_log_iff p q]
    linarith
  obtain ⟨s,hs,es⟩ := mv439 G E dg 1 b (by norm_num) hb.1
  obtain ⟨t,ht,et⟩ := mv439 G E dg b c bp bc
  have sp : 0<s := by linarith [hs.1]
  have tp : 0<t := by linarith [ht.1]
  have ps : 0<E s := by rw [es];exact div_pos (by linarith) (by linarith [hb.1])
  have pt : E t<0 := by rw [et];exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr bc)
  dsimp [E] at ps pt
  rw [lt_div_iff₀ (by positivity),zero_mul] at ps
  rw [div_lt_iff₀ (by positivity),zero_mul] at pt
  exact (Hmono439 m a k s t ha ha1 hk hkm hs.1 (hs.2.trans ht.1) ps).not_le pt.le

private theorem basic439 (m : ℕ) (a k u : ℝ) (ha : 0<a) (ha1 : a≤1)
    (hk : 1≤k) (hkm : k≤m) (hu : 1≤u) (hn : (m:ℝ)+1≤(2:ℝ)^k) :
    (m+1:ℝ)/(a+1)^k ≤ F439 m a k u := by
  have mp : (0:ℝ)<m := by linarith
  have kp : 0<k := by linarith
  have up : 0<u := by linarith
  have hd : F439 m a k 1=(m+1:ℝ)/(a+1)^k := by simp only [F439,one_pow,div_one];ring
  rw [← hd]
  rcases hu.eq_or_lt with h1|h1
  · exact le_of_eq (by rw [h1])
  by_contra! d
  let F := F439 m a k u
  have fp : 0<F := by dsimp [F,F439];positivity
  have q : F < 1/a^k := by
    apply lt_of_lt_of_le d
    rw [hd,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply le_trans (mul_le_mul_of_nonneg_right hn (by positivity))
    rw [← Real.mul_rpow (by norm_num) ha.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) kp.le
  let r := (1/F)^k⁻¹
  have rp : 0<r := by dsimp [r];positivity
  have rk : r^k=1/F := Real.rpow_inv_rpow (by positivity) kp.ne'
  have ra : a<r := by
    rw [← Real.rpow_lt_rpow_iff ha.le rp.le kp,rk,lt_div_iff₀ fp]
    rw [lt_div_iff₀ (by positivity)] at q
    linarith
  let v := u+1/(r-a)
  have vu : u<v := lt_add_of_pos_right _ (one_div_pos.mpr (sub_pos.mpr ra))
  have vp : 0<v := up.trans vu
  have v1 : 1/(r-a)<v^m := by
    have z : 1/(r-a)<v := lt_add_of_pos_left _ up
    have m1 : 1≤m := Nat.pos_of_ne_zero (by intro h;rw [h,Nat.cast_zero] at mp;linarith)
    exact z.trans_le (by simpa using pow_le_pow_right₀ (hu.trans vu.le) m1)
  have w : a+1/v^m<r := by
    rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by linarith)] at v1
    linarith
  have e : F < 1/(a+1/v^m)^k := by
    have z := Real.rpow_lt_rpow (show 0≤a+1/v^m by positivity) w kp
    rw [rk,lt_div_iff₀ fp] at z
    rw [lt_div_iff₀ (by positivity)]
    linarith
  exact turn439 m a k u v ha ha1 hk hkm h1 vu d
    (lt_of_lt_of_le e (le_add_of_nonneg_left (by positivity)))

private theorem step439 (m : ℕ) (a k u : ℝ) (ha : 0<a) (ha1 : a≤1)
    (hm : 1≤m) (hk : 1≤k) (hu : 1≤u) (hn : (m:ℝ)+1≤(2:ℝ)^k) :
    (m+1:ℝ)/(a+1)^k ≤ F439 m a k u := by
  rcases le_total k (m:ℝ) with h|h
  · exact basic439 m a k u ha ha1 hk h hu hn
  have h1 : (1:ℝ)≤m := by exact_mod_cast hm
  have mp : (0:ℝ)<m := by linarith
  have kp : 0<k := by linarith
  have up : 0<u := by linarith
  have big : (m:ℝ)+1≤(2:ℝ)^(m:ℝ) := by
    have q := one_add_mul_self_le_rpow_one_add (s:=1) (by norm_num) h1
    norm_num at q
    rw [Real.rpow_natCast];linarith
  let d := k/(m:ℝ)
  have dp : 0<d := by dsimp [d];positivity
  have d1 : 1≤d := (le_div_iff₀ mp).mpr (by linarith)
  have dm : (m:ℝ)*d=k := mul_div_cancel₀ _ mp.ne'
  have q := basic439 m a m u ha ha1 h1 le_rfl hu big
  let x := a+u
  let y := a+1/u^m
  have xp : 0<x := by dsimp [x];positivity
  have yp : 0<y := by dsimp [y];positivity
  have z (w : ℝ) (hw : 0<w) :
      1+d*((a+1)^(m:ℝ)*(1/w^(m:ℝ))-1) ≤ (a+1)^k*(1/w^k) := by
    have v := one_add_mul_self_le_rpow_one_add
      (show -1≤(a+1)^(m:ℝ)*(1/w^(m:ℝ))-1 by
        linarith [show 0≤(a+1)^(m:ℝ)*(1/w^(m:ℝ)) by positivity]) d1
    rw [add_sub_cancel,Real.mul_rpow (by positivity) (by positivity),Real.div_rpow
      (by norm_num) (by positivity),Real.one_rpow,← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hw.le,dm] at v
    exact v
  change (m+1:ℝ)/(a+1)^(m:ℝ) ≤ m*(1/x^(m:ℝ))+1/y^(m:ℝ) at q
  rw [div_le_iff₀ (by positivity)] at q
  change (m+1:ℝ)/(a+1)^k ≤ m*(1/x^k)+1/y^k
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left q dp.le,mul_le_mul_of_nonneg_left (z x xp) mp.le,z y yp]

private theorem aux439 {ι : Type} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s,0<a i) (h : ∏ i ∈ s,a i=1)
    (k : ℝ) (hk : 1≤k) (hn' : (s.card:ℝ)≤(2:ℝ)^k) (c : ℝ) (hc : 0<c) (hc1 : c≤1) :
    (s.card:ℝ)/(c+1)^k ≤ ∑ i ∈ s,1/(c+a i)^k := by
  classical
  induction s using Finset.strongInductionOn generalizing a c
  rename_i s ih
  rcases s.eq_empty_or_nonempty with e|e
  · simp [e]
  obtain ⟨i,hi,hm⟩ := s.exists_min_image a e
  let S := s.erase i
  let n := S.card
  have hn : s.card=n+1 := (Finset.card_erase_add_one hi).symm
  rw [← Finset.sum_erase_add _ _ hi,hn,Nat.cast_succ]
  rw [hn,Nat.cast_succ] at hn'
  have ai1 : a i≤1 := by
    by_contra! hn1
    have w := Finset.prod_le_prod (s:=S) (f:=fun _ => (1:ℝ)) (g:=a)
      (fun _ _ => by norm_num) (fun j hj => hn1.le.trans (hm j (Finset.mem_of_mem_erase hj)))
    rw [Finset.prod_const_one] at w
    rw [← Finset.prod_erase_mul _ _ hi] at h
    change (∏ j ∈ S,a j)*a i=1 at h
    nlinarith
  have xp := ha i hi
  rw [← Finset.prod_erase_mul _ _ hi] at h
  change (∏ j ∈ S,a j)*a i=1 at h
  by_cases h0 : n=0
  · have hS : S=∅ := Finset.card_eq_zero.mp h0
    simp [hS] at h
    simp [show s.erase i=∅ from hS,h0,h]
  have nn : 0<n := Nat.pos_of_ne_zero h0
  have po : 1≤∏ j ∈ S,a j := by
    apply le_of_mul_le_mul_right _ xp
    rw [h,one_mul];exact ai1
  let t := (∏ j ∈ S,a j)^((n:ℝ)⁻¹)
  have ht1 : 1≤t := Real.one_le_rpow po (by positivity)
  have tp : 0<t := by linarith
  have ht : t^n=∏ j ∈ S,a j := Real.rpow_inv_natCast_pow (by linarith) h0
  have x1 : a i=1/t^n := by rw [eq_div_iff (by positivity),ht,mul_comm,h]
  let b := fun j => a j/t
  have b0 (j) (hj : j∈S) : 0<b j := div_pos (ha j (Finset.mem_of_mem_erase hj)) tp
  have b1 : ∏ j ∈ S,b j=1 := by
    dsimp [b]
    rw [Finset.prod_div_distrib,prod_const,show S.card=n from rfl,ht]
    exact div_self (by linarith)
  have ih' := ih S (Finset.erase_ssubset hi) b b0 b1 (show (n:ℝ) ≤ (2:ℝ)^k by linarith)
    (c/t) (by positivity) ((div_le_iff₀ tp).mpr (by linarith))
  rw [show S.card=n from rfl] at ih'
  have p := div_le_div_of_nonneg_right ih' (show 0≤t^k by positivity)
  rw [div_div,← Real.mul_rpow (by positivity) tp.le,show (c/t+1)*t=c+t by field_simp,
    Finset.sum_div] at p
  have eq (j) (hj : j∈S) : 1/(c/t+b j)^k/t^k=1/(c+a j)^k := by
    have z := b0 j hj
    rw [div_div,← Real.mul_rpow (by positivity) tp.le,show (c/t+b j)*t=c+a j by dsimp [b];field_simp]
  rw [Finset.sum_congr rfl eq] at p
  apply le_trans (step439 n c k t hc hc1 nn hk ht1 hn')
  unfold F439
  rw [x1,← mul_div_assoc,mul_one]
  exact add_le_add_right p _

theorem ex439 {n : ℕ} (hn : 2≤n) (a : Fin n → ℝ) (ha : ∀ i,0<a i) (h : ∏ i,a i=1)
    (k : ℝ) (hk : Real.log n/Real.log 2≤k) :
    (n:ℝ)/(2:ℝ)^k ≤ ∑ i,1/(1+a i)^k := by
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  have np : (0:ℝ)<n := by linarith
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ lp] at hk
  have hk1 : 1≤k := by
    apply le_of_mul_le_mul_right _ lp
    rw [one_mul]
    exact (Real.log_le_log (by norm_num) hn').trans hk
  have h2 : (n:ℝ)≤(2:ℝ)^k := by
    rw [← Real.log_le_log_iff np (by positivity),Real.log_rpow (by norm_num)]
    exact hk
  have q := aux439 univ a (fun i _ => ha i) h k hk1 (by simpa using h2)
    1 (by norm_num) le_rfl
  simpa only [card_univ,Fintype.card_fin,one_add_one_eq_two] using q

theorem ex439optimal {n : ℕ} (hn : 2≤n) (k : ℝ) (hk : 0<k)
    (h : ∀ a : Fin n → ℝ,(∀ i,0<a i) → ∏ i,a i=1 → (n:ℝ)/(2:ℝ)^k ≤ ∑ i,1/(1+a i)^k) :
    Real.log n/Real.log 2≤k := by
  cases n with
  | zero => omega
  | succ m =>
    have mn : 1≤m := by omega
    have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m from mn)
    rw [Nat.cast_succ]
    have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
    rw [div_le_iff₀ lp]
    by_contra! c
    have l : (2:ℝ)^k < m+1 := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_rpow (by norm_num)]
      exact c
    let T := ((m:ℝ)+1)/(2:ℝ)^k
    have t : 1<T := by dsimp [T];rw [lt_div_iff₀ (by positivity),one_mul]; exact l
    let r := ((m:ℝ)/(T-1))^k⁻¹
    have tp : 0<T-1 := by linarith
    have rp : 0<r := by dsimp [r];positivity
    have rk : r^k=(m:ℝ)/(T-1) := Real.rpow_inv_rpow (by positivity) hk.ne'
    let a : Fin (m+1) → ℝ := Fin.cons (1/r^m) (fun _ : Fin m => r)
    have ap (i) : 0<a i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [a] using (show 0<1/r^m by positivity)
      · simpa [a] using rp
    have ph : ∏ i,a i=1 := by
      simp only [a,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,prod_const,card_univ,
        Fintype.card_fin,div_mul_cancel₀ _ (show r^m≠0 by positivity)]
    have q := h a ap ph
    simp only [a,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at q
    have b : 1/(1+1/r^m)^k<1 := by
      rw [div_lt_iff₀ (by positivity),one_mul]
      exact Real.one_lt_rpow (by linarith [show 0<1/r^m by positivity]) hk
    have d : m*(1/(1+r)^k)≤T-1 := by
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
      have w := Real.rpow_le_rpow rp.le (show r≤1+r by linarith) hk.le
      rw [rk,div_le_iff₀ tp] at w
      linarith
    change T≤1/(1+1/r^m)^k+m*(1/(1+r)^k) at q
    linarith

theorem ex439note {n : ℕ} (hn : 2≤n) (a : Fin n → ℝ) (ha : ∀ i,0<a i) (h : ∏ i,a i=1)
    (k : ℝ) (_hk : 0<k) :
    min 1 ((n:ℝ)/(2:ℝ)^k) ≤ ∑ i,1/(1+a i)^k := by
  let c := Real.log n/Real.log 2
  rcases le_total c k with ck|ck
  · exact (min_le_right _ _).trans (ex439 hn a ha h k ck)
  have h2 : (2:ℝ)^c=n := by
    have np : (0:ℝ)<n := by linarith [show (2:ℝ)≤n by exact_mod_cast hn]
    have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.rpow_def_of_pos (by norm_num),show Real.log 2*c=Real.log n from
      mul_div_cancel₀ _ lp.ne',Real.exp_log np]
  have q := ex439 hn a ha h c le_rfl
  have np : (0:ℝ)<n := by linarith [show (2:ℝ)≤n by exact_mod_cast hn]
  rw [h2,div_self np.ne'] at q
  apply le_trans ((min_le_left _ _).trans q)
  exact sum_le_sum (fun i _ => one_div_le_one_div_of_le
    (Real.rpow_pos_of_pos (by linarith [ha i]) _) (Real.rpow_le_rpow_of_exponent_le
      (by linarith [ha i]) ck))

end V34

#print axioms V34.ex439
#print axioms V34.ex439optimal
#print axioms V34.ex439note
