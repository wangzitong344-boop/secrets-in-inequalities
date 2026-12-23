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

private theorem reverse34 (f d : ℝ → ℝ) (c : ℝ) (hc : 0≤c)
    (der : ∀ u : ℝ,0<u → u<1 → HasDerivAt f (d u) u)
    (ord : ∀ m t x : ℝ,1≤m → 0<t → t≤x → m*t+x≤1 → c*(m*t+x)≤m+1 → d t≤d x)
    (neg : ∀ u : ℝ,0<u → u<1 → d u<0)
    {n : ℕ} (hn : 2≤(n:ℝ)) (cn : c≤n) (a : Fin n → ℝ) (ha : ∀ i,0<a i)
    (sum : ∑ i,f (a i)=n*f (1/(n:ℝ))) : 1≤∑ i,a i := by
  by_contra! h
  have np : (0:ℝ)<n := by linarith
  have ne : (univ : Finset (Fin n)).Nonempty := Finset.card_pos.mp
    (by rw [card_univ,Fintype.card_fin];exact_mod_cast np)
  let r := (∑ i,a i)/(n:ℝ)
  have rp : 0<r := div_pos (sum_pos (fun i _ => ha i) ne) np
  have r1 : r<1/(n:ℝ) := div_lt_div_of_pos_right h np
  have nm : 1/(n:ℝ)<1 := by rw [div_lt_iff₀ np];linarith
  let R := fun m u : ℝ => m*u≤1 ∧ c*u≤1
  have down (m t v : ℝ) (hm : 1≤m) (ht : 0≤t) (tv : t≤v) (hv : R (m+1) v) :
      R m t := by
    obtain ⟨u,w⟩ := hv
    constructor <;> nlinarith
  have step (m t x v : ℝ) (hm : 1≤m) (_ : 0≤t) (ht : True → 0<t) (tx : t≤x)
      (e : m*t+x=(m+1)*v) (hv : R (m+1) v) : (m+1)*f v ≤ m*f t+f x := by
    have h0 := ht trivial
    have x1 : x<1 := by nlinarith [hv.1]
    apply dsmooth f d m t x v hm tx e
      (fun u tu ux => der u (h0.trans_le tu) (ux.trans_lt x1))
    intro u w tu uw eq
    apply ord m u w hm (h0.trans_le tu) uw (eq.le.trans hv.1)
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left hv.2 (show 0≤m+1 by linarith)]
  have sr : ∑ i,a i=(n:ℝ)*r := (mul_div_cancel₀ _ np.ne').symm
  have rh : R n r := by
    constructor
    · rw [← sr];exact h.le
    · linarith only [h,sr,mul_le_mul_of_nonneg_right cn rp.le]
  have q := smooth True R f down step univ a (fun i _ => (ha i).le)
    (fun _ i _ => ha i) r (by simpa using sr) (by simpa using rh)
  simp only [card_univ,Fintype.card_fin,sum] at q
  have le : f r≤f (1/(n:ℝ)) := le_of_mul_le_mul_left q np
  have m : StrictAntiOn f (Set.Icc r (1/(n:ℝ))) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun x hx => (der x (rp.trans_le hx.1) (hx.2.trans_lt nm)).continuousAt.continuousWithinAt
    · intro x hx
      have l := Set.mem_Icc.mp (interior_subset hx)
      have p := rp.trans_le l.1
      have p' := l.2.trans_lt nm
      rw [(der _ p p').deriv]
      exact neg _ p p'
  exact not_lt_of_ge le (m ⟨le_rfl,r1.le⟩ ⟨r1.le,le_rfl⟩ r1)

private lemma sqrtDeriv43 (u : ℝ) (hu : 0<u) : HasDerivAt Real.sqrt (1/(2*√u)) u := by
  rw [hasDerivAt_iff_tendsto_slope]
  have q : Tendsto (fun x : ℝ => 1/(√x+√u)) (𝓝[≠] u) (𝓝 (1/(2*√u))) := by
    rw [two_mul]
    exact tendsto_const_nhds.div ((Real.continuous_sqrt.continuousWithinAt).add
      tendsto_const_nhds) (by positivity)
  apply q.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu)] with x hx hx0
  change x≠u at hx
  change 0<x at hx0
  rw [slope_def_field,div_eq_div_iff (by positivity) (sub_ne_zero.mpr hx)]
  linarith only [Real.sq_sqrt hx0.le,Real.sq_sqrt hu.le]

private noncomputable def f43 (u : ℝ) := Real.log (√(1-u))-Real.log (1-√(1-u))
private noncomputable def d43 (u : ℝ) := -1/(2*(√(1-u))^2*(1-√(1-u)))

private lemma sq43 (u : ℝ) (hu : 0<u) (hu1 : u<1) : 0<√(1-u) ∧ √(1-u)<1 := by
  exact ⟨Real.sqrt_pos.mpr (by linarith), (Real.sqrt_lt' (by norm_num)).mpr (by linarith)⟩

private theorem deriv43 (u : ℝ) (hu : 0<u) (hu1 : u<1) : HasDerivAt f43 (d43 u) u := by
  obtain ⟨p,p1⟩ := sq43 u hu hu1
  have p2 : 0<1-√(1-u) := by linarith
  have h1 : HasDerivAt (fun z : ℝ => √(1-z)) (-(1/(2*√(1-u)))) u := by
    convert (sqrtDeriv43 (1-u) (by linarith)).comp u
      ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id' u)) using 1
    dsimp;ring
  have h2 := (hasDerivAt_const u (1:ℝ)).sub h1
  convert ((logDeriv37 _ p).comp u h1).sub ((logDeriv37 _ p2).comp u h2) using 1
  dsimp [d43]
  field_simp
  ring

private theorem ord43 (m t x : ℝ) (hm : 1≤m) (ht : 0<t) (tx : t≤x)
    (e : m*t+x≤1) (_ : 2*(m*t+x)≤m+1) : d43 t ≤ d43 x := by
  have v : t+x≤1 := by nlinarith
  have x1 : x<1 := by linarith
  have t1 : t<1 := by linarith
  have xp := ht.trans_le tx
  obtain ⟨u,u1⟩ := sq43 t ht t1
  obtain ⟨w,w1⟩ := sq43 x xp x1
  have z := Real.sqrt_le_sqrt (show 1-x≤1-t by linarith)
  let A := √(1-t)
  let B := √(1-x)
  have a2 : A^2=1-t := Real.sq_sqrt (by linarith)
  have b2 : B^2=1-x := Real.sq_sqrt (by linarith)
  have c : 0≤A^2+A*B+B^2-A-B := by linarith only [sq_nonneg (A+B-1),a2,b2,v]
  have uz : 0<1-√(1-t) := by linarith
  have wz : 0<1-√(1-x) := by linarith
  unfold d43
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  change -1*(2*B^2*(1-B))≤ -1*(2*A^2*(1-A))
  linarith only [mul_nonneg (sub_nonneg.mpr (show B≤A from z)) c]

private theorem val43 (p a y : ℝ) (hp : 0<p) (ha : 0<a) (e : 1-y=(p/(p+a))^2) :
    f43 y=Real.log p-Real.log a := by
  unfold f43
  rw [e,Real.sqrt_sq (by positivity),show 1-p/(p+a)=a/(p+a) by field_simp,
    Real.log_div hp.ne' (by positivity),Real.log_div ha.ne' (by positivity)]
  ring

theorem prac43 {n : ℕ} (hn : 1≤n) (a : Fin n → ℝ) (ha : ∀ i,0<a i) (h : ∏ i,a i=1) :
    let p := √((n:ℝ)-1)/(√(n:ℝ)-√((n:ℝ)-1))
    (∑ i,1/(p+a i)^2)≤(n:ℝ)/(p+1)^2 := by
  intro p
  by_cases h1 : n=1
  · subst n
    simp at h ⊢
    rw [h]
  have hn' : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
  have np : (0:ℝ)<n := by linarith
  have nm : (0:ℝ)<n-1 := by linarith
  have u : 0<√(n:ℝ)-√((n:ℝ)-1) :=
    sub_pos.mpr (Real.sqrt_lt_sqrt nm.le (by linarith))
  have pp : 0<p := by dsimp [p]; positivity
  have v0 : 1-1/(n:ℝ)=(p/(p+1))^2 := by
    have eq : p/(p+1)=√((n:ℝ)-1)/√(n:ℝ) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      dsimp [p];field_simp
    rw [eq,div_pow,Real.sq_sqrt nm.le,Real.sq_sqrt np.le];field_simp
  let y := fun i => 1-(p/(p+a i))^2
  have yp (i) : 0<y i := by
    have ai := ha i
    have w : p/(p+a i)<1 := by rw [div_lt_iff₀ (by positivity)];linarith
    dsimp [y];nlinarith [show 0<p/(p+a i) by positivity]
  have vi (i) : f43 (y i) = Real.log p-Real.log (a i) :=
    val43 p _ _ pp (ha i) (by dsimp [y];ring)
  have sum : ∑ i,f43 (y i)=n*f43 (1/(n:ℝ)) := by
    simp only [vi,val43 p 1 _ pp (by norm_num) v0,sum_sub_distrib,
      ← Real.log_prod _ _ (fun i _ => (ha i).ne'),h,Real.log_one,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_fin]
    ring
  have neg (u : ℝ) (hu : 0<u) (hu1 : u<1) : d43 u<0 := by
    obtain ⟨p1,p2⟩ := sq43 u hu hu1
    have p3 : 0<1-√(1-u) := by linarith
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have q := reverse34 f43 d43 2 (by norm_num) deriv43 ord43 neg hn' hn' y yp sum
  dsimp [y] at q
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at q
  have eq : (n:ℝ)-1=p^2*((n:ℝ)/(p+1)^2) := by
    rw [div_pow] at v0
    have z := congrArg (fun r : ℝ => r*n) v0
    dsimp at z
    rw [sub_mul,div_mul_cancel₀ _ np.ne'] at z
    rw [one_mul] at z
    rw [z];ring
  apply le_of_mul_le_mul_left _ (show 0<p^2 by positivity)
  rw [← eq,Finset.mul_sum]
  simp only [div_pow,← mul_div_assoc,mul_one] at q ⊢
  linarith

end V34

#print axioms V34.prac43
