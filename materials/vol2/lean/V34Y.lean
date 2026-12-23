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
private lemma step44 (m p t x r : ℝ) (hm : 1≤m) (_hp : 0≤p) (hr : 0<r)
    (hx : 0≤x) (hx1 : x≤r) (ht : r≤t) (ht1 : t<1)
    (e : m*t^2+x^2=(m+1)*r^2) (pm : p^2*m≤m+1) (thr : 1≤r^2*(p^2+p+1)) :
    (m+1)*(r/(1-r^2)) ≤ m*(t/(1-t^2))+x/(1-x^2) := by
  have mt : 0<m := by linarith
  have tp : 0<t := by linarith
  have up : 0<1-t^2 := by nlinarith
  have vp : 0<1-x^2 := by nlinarith
  have rp : 0<1-r^2 := by nlinarith
  have q : (r*p)^2 ≤ t^2+x^2 := by
    apply le_of_mul_le_mul_left _ mt
    linarith only [e,mul_le_mul_of_nonneg_left pm (sq_nonneg r),
      mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg x)]
  have l : r*p≤t+x := by nlinarith [mul_nonneg tp.le hx,mul_nonneg hr.le _hp]
  have c : (1+r*x)/((x+r)*(1-x^2)) ≤ (1+r*t)/((t+r)*(1-t^2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have w : 0≤ -1+r^2+r*(t+x)+(t^2+t*x+x^2)+r*t*x*(t+x)+r^2*t*x := by
      linarith only [thr,q,mul_le_mul_of_nonneg_left l hr.le,mul_nonneg tp.le hx,
        show 0≤r*t*x*(t+x) by positivity,show 0≤r^2*t*x by positivity]
    linarith only [mul_nonneg (show 0≤t-x by linarith) w]
  have id (u : ℝ) (hu : 0≤u) (hu1 : 0<1-u^2) :
      u/(1-u^2)-r/(1-r^2)= (u^2-r^2)*((1+r*u)/((u+r)*(1-u^2)))/(1-r^2) := by
    field_simp
    ring
  have h1 := id t tp.le up
  have h2 := id x hx vp
  have z : m*(t^2-r^2)= -(x^2-r^2) := by linarith
  have i : 0≤m*(t/(1-t^2)-r/(1-r^2))+(x/(1-x^2)-r/(1-r^2)) := by
    rw [h1,h2,← mul_div_assoc,← mul_assoc,z,← add_div]
    apply div_nonneg _ rp.le
    linarith only [mul_le_mul_of_nonneg_left c (show 0≤ -(x^2-r^2) by nlinarith)]
  linarith

private theorem aux44 {ι : Type} (p : ℝ) (hp : 0≤p)
    (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s,0≤a i) (ha1 : ∀ i ∈ s,a i<1)
    (r : ℝ) (hr : 0<r) (h : ∑ i ∈ s,(a i)^2=s.card*r^2)
    (pm : p^2*((s.card:ℝ)-1)≤s.card) (hp1 : 1≤p^2)
    (thr : 1≤r^2*(p^2+p+1)) :
    (s.card:ℝ)*(r/(1-r^2)) ≤ ∑ i ∈ s,a i/(1-(a i)^2) := by
  classical
  induction s using Finset.strongInductionOn generalizing r
  rename_i s ih
  rcases s.eq_empty_or_nonempty with e|e
  · simp [e]
  obtain ⟨i,hi,hm⟩ := s.exists_min_image (fun j => (a j)^2) e
  let S := s.erase i
  let m := S.card
  have hs : s.card=m+1 := (Finset.card_erase_add_one hi).symm
  rw [← Finset.sum_erase_add _ _ hi,hs,Nat.cast_succ] at h ⊢
  rw [hs,Nat.cast_succ,add_sub_cancel_right] at pm
  change (∑ j ∈ S,(a j)^2)+(a i)^2=((m:ℝ)+1)*r^2 at h
  have xp := ha i hi
  by_cases h0 : m=0
  · have hS : S=∅ := Finset.card_eq_zero.mp h0
    rw [hS,h0,sum_empty,Nat.cast_zero] at h
    have x1 : a i=r := by nlinarith
    simp [show s.erase i=∅ from hS,h0,x1]
  have mp : 0<(m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have mm : (1:ℝ)≤m := by exact_mod_cast (Nat.pos_of_ne_zero h0 : 1≤m)
  let t := √((∑ j ∈ S,(a j)^2)/(m:ℝ))
  have hS (j) (hj : j∈S) : 0≤a j := ha _ (Finset.mem_of_mem_erase hj)
  have hS1 (j) (hj : j∈S) : a j<1 := ha1 _ (Finset.mem_of_mem_erase hj)
  have sp : 0≤∑ j ∈ S,(a j)^2 := sum_nonneg (fun j _ => sq_nonneg _)
  have tp : 0≤t := Real.sqrt_nonneg _
  have tt : t^2=(∑ j ∈ S,(a j)^2)/(m:ℝ) := Real.sq_sqrt (by positivity)
  have st : ∑ j ∈ S,(a j)^2=(m:ℝ)*t^2 := by rw [tt,mul_div_cancel₀ _ mp.ne']
  rw [st] at h
  have xt : (a i)^2≤t^2 := by
    have q := sum_le_sum (s:=S) (fun j hj => hm j (Finset.mem_of_mem_erase hj))
    rw [sum_const,nsmul_eq_mul,st] at q
    exact le_of_mul_le_mul_left q mp
  have tr : r≤t := by
    have z : r^2≤t^2 := by apply le_of_mul_le_mul_left _ (show 0<(m:ℝ)+1 by positivity);linarith only [xt,h]
    nlinarith
  have xr : a i≤r := by
    have z : r^2≤t^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left z mp.le]
  have t1 : t<1 := by
    have q := sum_lt_sum_of_nonempty (s:=S) (Finset.card_pos.mp (Nat.pos_of_ne_zero h0 : 0<m))
      (fun j hj => show (a j)^2<1 by nlinarith [hS j hj,hS1 j hj])
    rw [st,sum_const,nsmul_eq_mul,mul_one] at q
    change (m:ℝ)*t^2<m at q
    have t2 : t^2<1 := by nlinarith
    nlinarith
  have pm' : p^2*((m:ℝ)-1)≤m := by linarith
  have thr' : 1≤t^2*(p^2+p+1) :=
    thr.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
  have q := ih S (Finset.erase_ssubset hi) hS hS1 t (hr.trans_le tr) st pm' thr'
  apply le_trans (step44 m p t (a i) r mm hp hr xp xr tr t1 h pm thr)
  exact add_le_add_right q _

theorem prac44 {n : ℕ} (hn : 2≤n) (x : Fin n → ℝ) (hx : ∀ i,0≤x i) (hx1 : ∀ i,x i<1)
    (r : ℝ) (h : (∑ i,x i)/(n:ℝ)=r)
    (hr : 1/((n:ℝ)/(n-1)+√((n:ℝ)/(n-1))+1)≤r) :
    n*√r/(1-r) ≤ ∑ i,√(x i)/(1-x i) := by
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  have np : (0:ℝ)<n := by linarith
  have nm : (0:ℝ)<n-1 := by linarith
  let p := √((n:ℝ)/(n-1))
  have hp : 0≤p := Real.sqrt_nonneg _
  have pp : p^2=(n:ℝ)/(n-1) := Real.sq_sqrt (by positivity)
  have pm : p^2*((n:ℝ)-1)≤n := by rw [pp,div_mul_cancel₀ _ nm.ne']
  have hp1 : 1≤p^2 := by rw [pp,le_div_iff₀ nm]; linarith
  have rp : 0<r := lt_of_lt_of_le (by positivity) hr
  have sq : (√r)^2=r := Real.sq_sqrt rp.le
  have thr : 1≤(√r)^2*(p^2+p+1) := by
    rw [sq,pp]
    exact (div_le_iff₀ (by positivity)).mp hr
  have q := aux44 p hp univ (fun i => √(x i)) (fun i _ => Real.sqrt_nonneg _)
    (fun i _ => Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hx1 i)) (√r)
    (by positivity) (by
      simp only [card_univ,Fintype.card_fin,sq,Real.sq_sqrt (hx _)]
      rw [mul_comm,← div_eq_iff np.ne'];exact h) (by simpa using pm) hp1 thr
  simpa only [card_univ,Fintype.card_fin,sq,Real.sq_sqrt (hx _),mul_div_assoc] using q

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

private noncomputable def f41 (u : ℝ) := Real.log (1+u^2)-Real.log (1+u)
private noncomputable def d41 (u : ℝ) := 2*u/(1+u^2)-1/(1+u)

private lemma deriv41 (u : ℝ) (hu : 0≤u) : HasDerivAt f41 (d41 u) u := by
  have id := hasDerivAt_id' u
  have h1 : HasDerivAt (fun z : ℝ => 1+z^2) (2*u) u := by
    convert (hasDerivAt_const u (1:ℝ)).add (id.mul id) using 1
    · ext z;dsimp;ring
    · dsimp;ring
  have h2 : HasDerivAt (fun z : ℝ => 1+z) 1 u := by
    simpa using (hasDerivAt_const u (1:ℝ)).add id
  convert ((logDeriv37 (1+u^2) (by positivity)).comp u h1).sub
    ((logDeriv37 (1+u) (by positivity)).comp u h2) using 1
  dsimp [d41];ring

private lemma order41 (x t : ℝ) (ht : 0≤t) (hx : t≤x) (hm : x+4*t≤5) : d41 t≤d41 x := by
  have xp := ht.trans hx
  have pp := mul_nonneg xp ht
  have u : x*t≤25/16 := by
    have q : (x+4*t)^2≤25 := by nlinarith
    linarith only [q,sq_nonneg (x-4*t)]
  have v : 8/5*(x*t)≤x+t := by
    have z : (8/5*(x*t))^2≤(x+t)^2 := by
      linarith only [mul_le_mul_of_nonneg_right u pp,sq_nonneg (x-t)]
    nlinarith only [z,show 0≤x+t by positivity]
  have w : 0 ≤ (1+x^2)*(1+t^2)+2*(1-x*t)*(1+x)*(1+t) := by
    have y : (1+3/5*(x*t))^2≤(x+t+1-x*t)^2 := by
      exact pow_le_pow_left₀ (by positivity) (by linarith only [v]) 2
    linarith only [y,u,pp,mul_le_mul_of_nonneg_right u pp]
  unfold d41
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hx) w]

private theorem smooth {ι : Type} (strict : Prop) (R : ℝ → ℝ → Prop) (f : ℝ → ℝ)
    (down : ∀ (m t r : ℝ),1≤m → 0≤t → t≤r → R (m+1) r → R m t)
    (step : ∀ (m t x r : ℝ),1≤m → 0≤t → (strict → 0<t) → t≤x → m*t+x=(m+1)*r →
       R (m+1) r → (m+1)*f r ≤ m*f t+f x)
    (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s,0≤a i) (hp : strict → ∀ i ∈ s,0<a i)
    (r : ℝ) (h : ∑ i ∈ s,a i=s.card*r) (hr : R s.card r) :
    (s.card:ℝ)*f r ≤ ∑ i ∈ s,f (a i) := by
  classical
  induction s using Finset.strongInductionOn generalizing r
  rename_i s ih
  rcases s.eq_empty_or_nonempty with e|e
  · simp [e]
  obtain ⟨i,hi,hm⟩ := s.exists_max_image a e
  let S := s.erase i
  let n := S.card
  have hn : s.card=n+1 := (Finset.card_erase_add_one hi).symm
  rw [← Finset.sum_erase_add _ _ hi,hn,Nat.cast_succ] at h ⊢
  rw [hn,Nat.cast_succ] at hr
  change (∑ j ∈ S,a j)+a i=((n:ℝ)+1)*r at h
  by_cases h0 : n=0
  · have hS : S=∅ := Finset.card_eq_zero.mp h0
    simp [hS,h0] at h
    simp [show s.erase i=∅ from hS,h0,h]
  have np : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have nn : (1:ℝ)≤n := by exact_mod_cast (Nat.pos_of_ne_zero h0 : 1≤n)
  let t := (∑ j ∈ S,a j)/(n:ℝ)
  have hs (j) (hj : j∈S) : 0≤a j := ha _ (Finset.mem_of_mem_erase hj)
  have hs' (e : strict) (j) (hj : j∈S) : 0<a j := hp e _ (Finset.mem_of_mem_erase hj)
  have tp : 0≤t := div_nonneg (sum_nonneg hs) np.le
  have tp' (e : strict) : 0<t := div_pos (sum_pos (hs' e)
    (Finset.card_pos.mp (Nat.pos_of_ne_zero h0 : 0<n))) np
  have st : ∑ j ∈ S,a j=(n:ℝ)*t := by dsimp [t]; rw [mul_div_cancel₀ _ np.ne']
  rw [st] at h
  have tx : t≤a i := by
    have q := sum_le_sum (s:=S) (fun j hj => hm j (Finset.mem_of_mem_erase hj))
    rw [sum_const,nsmul_eq_mul,st] at q
    exact le_of_mul_le_mul_left q np
  have tr : t≤r := by apply le_of_mul_le_mul_left _ (show (0:ℝ)<n+1 by positivity);linarith
  have q := ih S (Finset.erase_ssubset hi) hs hs' t st (down n t r nn tp tr hr)
  exact le_trans (step n t (a i) r nn tp tp' tx h hr) (add_le_add_right q _)

private theorem dsmooth (f d : ℝ → ℝ) (m t x r : ℝ)
    (hm : 1≤m) (tx : t≤x) (e : m*t+x=(m+1)*r)
    (der : ∀ u : ℝ,t≤u → u≤x → HasDerivAt f (d u) u)
    (ord : ∀ u v : ℝ,t≤u → u≤v → m*u+v=(m+1)*r → d u≤d v) :
    (m+1)*f r ≤ m*f t+f x := by
  have mp : 0<m := by linarith
  have tr : t≤r := by apply le_of_mul_le_mul_left _ (show 0<m+1 by positivity);linarith
  have rx : r≤x := by nlinarith
  let y := fun u => (m+1)*r-m*u
  let F := fun u => m*f u+f (y u)
  let D := fun u => m*(d u-d (y u))
  have p (u) (h : u∈Set.Icc t r) : u≤y u ∧ y u≤x := by
    obtain ⟨h1,h2⟩ := h
    dsimp [y];constructor <;> nlinarith
  have deriv (u) (h : u∈Set.Icc t r) : HasDerivAt F (D u) u := by
    have z := p u h
    have dy : HasDerivAt y (-m) u := by
      simpa using (hasDerivAt_const u ((m+1)*r)).sub ((hasDerivAt_id' u).const_mul m)
    have df := ((der u h.1 (h.2.trans rx)).const_mul m).add
      ((der (y u) (h.1.trans z.1) z.2).comp u dy)
    convert df using 1
    dsimp [D];ring
  have mono : AntitoneOn F (Set.Icc t r) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=D) (convex_Icc _ _)
    · exact fun u hu => (deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (deriv u (interior_subset hu)).hasDerivWithinAt
    · intro u hu
      have h := interior_subset hu
      exact mul_nonpos_of_nonneg_of_nonpos mp.le (sub_nonpos.mpr
        (ord u (y u) h.1 (p u h).1 (by dsimp [y];ring)))
  have q := mono (show t∈Set.Icc t r from ⟨le_rfl,tr⟩) ⟨tr,le_rfl⟩ tr
  dsimp [F] at q
  rw [show y r=r by dsimp [y];ring,show y t=x by dsimp [y];linarith] at q
  linarith

theorem prac41 (a : Fin 5 → ℝ) (ha : ∀ i,0≤a i) (h : ∑ i,a i=5) :
    (∏ i,(1+a i)) ≤ (∏ i,(1+(a i)^2)) := by
  let R := fun n r : ℝ => n≤5 ∧ r≤1
  have down (m t r : ℝ) (_ : 1≤m) (_ : 0≤t) (tr : t≤r) (hr : R (m+1) r) : R m t :=
    ⟨by linarith [hr.1],tr.trans hr.2⟩
  have step (m t x r : ℝ) (hm : 1≤m) (ht : 0≤t) (_ : False → 0<t) (tx : t≤x)
      (e : m*t+x=(m+1)*r) (hr : R (m+1) r) : (m+1)*f41 r≤m*f41 t+f41 x := by
    apply dsmooth f41 d41 m t x r hm tx e (fun u hu _ => deriv41 u (ht.trans hu))
    intro u v tu uv eq
    have ur : u≤r := by apply le_of_mul_le_mul_left _ (show 0<m+1 by linarith);linarith
    apply order41 v u (ht.trans tu) uv
    linarith only [mul_le_mul_of_nonneg_left ur (show 0≤4-m by linarith [hr.1]),hr.2,eq]
  have q := smooth False R f41 down step univ a (fun i _ => ha i)
    (fun h => h.elim) 1 (by simpa using h) (by norm_num [R])
  simp only [f41,sum_sub_distrib,one_pow,sub_self,mul_zero] at q
  have p (i) (_ : i∈univ) : 0<1+a i := by linarith [ha i]
  have u (i) (_ : i∈univ) : 0<1+(a i)^2 := by positivity
  rw [← Real.log_le_log_iff (prod_pos p) (prod_pos u),Real.log_prod _ _ (fun i hi => (p i hi).ne'),
    Real.log_prod _ _ (fun i hi => (u i hi).ne')]
  linarith

end V34

#print axioms V34.prac44
#print axioms V34.prac41
