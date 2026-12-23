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

private noncomputable def f433 (u : ℝ) := 2*Real.log (1-u)-Real.log u-Real.log (2-u)
private noncomputable def d433 (u : ℝ) := -2/((1-u)*u*(2-u))

private theorem deriv433 (u : ℝ) (hu : 0<u) (hu1 : u<1) : HasDerivAt f433 (d433 u) u := by
  have d := hasDerivAt_id' u
  have v : 0<1-u := by linarith
  have w : 0<2-u := by linarith
  have d1 := (logDeriv37 (1-u) v).comp u ((hasDerivAt_const u (1:ℝ)).sub d)
  have d2 := (logDeriv37 (2-u) w).comp u ((hasDerivAt_const u (2:ℝ)).sub d)
  convert (((d1.const_mul 2).sub (logDeriv37 u hu)).sub d2) using 1
  dsimp [d433]
  field_simp
  ring

private theorem ord433 (m t x : ℝ) (hm : 1≤m) (ht : 0<t) (tx : t≤x)
    (e : m*t+x≤1) (e' : 3*(m*t+x)≤m+1) :
    d433 t ≤ d433 x := by
  have x1 : x<1 := by nlinarith
  have xp := ht.trans_le tx
  have v : 0<1-t := by linarith
  have w : 0<2-t := by linarith
  have v1 : 0<1-x := by linarith
  have w1 : 0<2-x := by linarith
  have z : 0≤2-3*(t+x)+t^2+t*x+x^2 := by
    have l : 2*t+x≤1 := by
      rcases le_total 2 m with h|h
      · nlinarith
      · have r : t≤1/3 := by nlinarith
        linarith only [e',mul_le_mul_of_nonneg_right h (show 0≤1-3*t by linarith)]
    linarith only [mul_nonneg (show 0≤1-2*t-x by linarith) (show 0≤2+t-x by linarith),sq_nonneg t]
  unfold d433
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr tx) z]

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

private theorem val433 (y k : ℝ) (hy : 0<y) (hy1 : y<1) (e : (1+k)*(1-y)^2=1) :
    f433 y= - Real.log k := by
  have yp : 0<1-y := by linarith
  have yq : 0<2-y := by linarith
  have q : k=y*(2-y)/(1-y)^2 := by rw [eq_div_iff (by positivity)];linarith
  rw [q,Real.log_div (by positivity) (by positivity),Real.log_mul hy.ne' yq.ne',Real.log_pow]
  norm_num [f433]
  ring

theorem ex433 {n : ℕ} (hn : 3≤n) (a : Fin n → ℝ) (ha : ∀ i,0<a i) (h : ∏ i,a i=1) :
    let k := (2*(n:ℝ)-1)/(n-1)^2
    (∑ i,1/√(1+k*a i)) ≤ (n:ℝ)-1 := by
  intro k
  have hn' : (3:ℝ)≤n := by exact_mod_cast hn
  have np : (0:ℝ)<n := by linarith
  have nm : (0:ℝ)<n-1 := by linarith
  have kp : 0<k := div_pos (by linarith) (by positivity)
  let y := fun i => 1-1/√(1+k*a i)
  have sq (i) : 1<√(1+k*a i) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [mul_pos kp (ha i)]
  have yp (i) : 0<y i := by
    have s := sq i
    dsimp [y]
    rw [sub_pos,div_lt_iff₀ (by linarith)]
    linarith
  have v (i) : f433 (y i)= - Real.log (k*a i) := by
    have h1 : 0<√(1+k*a i) := by linarith [sq i]
    apply val433 _ _ (yp i) (by dsimp [y];linarith [show 0<1/√(1+k*a i) by positivity])
    have hi := ha i
    dsimp [y]
    rw [sub_sub_cancel,div_pow,Real.sq_sqrt (by positivity)]
    field_simp
  have v0 : f433 (1/(n:ℝ))= - Real.log k := by
    apply val433 _ _ (by positivity) (by rw [div_lt_iff₀ np];linarith)
    dsimp [k];field_simp;ring
  have sum : ∑ i,f433 (y i)=n*f433 (1/(n:ℝ)) := by
    simp only [v,v0,Real.log_mul kp.ne' (ha _).ne',sum_neg_distrib,sum_add_distrib,
      ← Real.log_prod _ _ (fun i _ => (ha i).ne'),h,Real.log_one,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_fin]
    ring
  have neg (u : ℝ) (hu : 0<u) (hu1 : u<1) : d433 u<0 :=
    div_neg_of_neg_of_pos (by norm_num)
      (mul_pos (mul_pos (by linarith) hu) (by linarith))
  have q := reverse34 f433 d433 3 (by norm_num) deriv433 ord433 neg (by linarith) hn' y yp sum
  dsimp [y] at q
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at q
  linarith

theorem ex433optimal {n : ℕ} (hn : 3≤n) (c : ℝ) (hc : 0<c)
    (h : ∀ a : Fin n → ℝ, (∀ i,0<a i) → ∏ i,a i=1 → (∑ i,1/√(1+c*a i)) ≤ (n:ℝ)-1) :
    (2*(n:ℝ)-1)/(n-1)^2 ≤ c := by
  have q := h (fun _ => 1) (by intros;norm_num) (by simp)
  simp only [mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at q
  have hn' : (3:ℝ)≤n := by exact_mod_cast hn
  have nm : (0:ℝ)<n-1 := by linarith
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at q
  have z := pow_le_pow_left₀ (show (0:ℝ)≤n by positivity) q 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at z
  rw [div_le_iff₀ (by positivity)]
  linarith only [z]

end V34

#print axioms V34.ex433
#print axioms V34.ex433optimal
