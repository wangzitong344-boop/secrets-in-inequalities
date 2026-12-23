import Mathlib.Analysis.Calculus.Deriv.MeanValue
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
private lemma dinv423 (u : ℝ) (hu : 0<u) :
    HasDerivAt (fun x : ℝ => 1/x) (-1/(u*u)) u := by
  rw [hasDerivAt_iff_tendsto_slope]
  have q : Tendsto (fun x : ℝ => -1/(x*u)) (𝓝[≠] u) (𝓝 (-1/(u*u))) :=
    tendsto_const_nhds.div (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.mul_const u)) (by positivity)
  apply q.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu)] with x hx hx0
  change x≠u at hx
  change 0<x at hx0
  rw [slope_def_field]
  field_simp [sub_ne_zero.mpr hx]
  ring

private lemma dpow423 (n : ℕ) (u : ℝ) (hu : 0<u) :
    HasDerivAt (fun z : ℝ => 1/z^n) (-(n:ℝ)/(u^n*u)) u := by
  induction n with
  | zero => simpa using hasDerivAt_const u (1:ℝ)
  | succ n ih =>
    have d := ih.mul (dinv423 u hu)
    simp only [pow_succ,Nat.cast_succ]
    convert d using 1
    · ext z;rw [div_mul_div_comm,one_mul]
    · dsimp;field_simp;ring


private theorem bern (u : ℝ) (hu : -1≤u) (n : ℕ) :
    1+(n:ℝ)*u ≤ (1+u)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith only [mul_le_mul_of_nonneg_right ih (show 0≤1+u by linarith),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg u)]

private lemma step423 (n : ℕ) (hn : 0<n) (k : ℝ)
    (hk : ∀ u : ℝ,1≤u → k≤u+1/u^n)
    (t : ℝ) (ht : 1≤t) :
    2*k*(n*t+1/t^n-(n+1)) ≤ n*t^2+(1/t^n)^2-(n+1) := by
  let F := fun u : ℝ => n*u^2+(1/u^n)^2-2*k*(n*u+1/u^n)
  let D := fun u : ℝ => 2*n*(1-1/(u^n*u))*(u+1/u^n-k)
  have deriv (u : ℝ) (hu : 1≤u) : HasDerivAt F (D u) u := by
    have up : 0<u := by linarith
    have hp := dpow423 n u up
    have hd := ((((hasDerivAt_id' u).mul (hasDerivAt_id' u)).const_mul (n:ℝ)).add
      (hp.mul hp)).sub ((((hasDerivAt_id' u).const_mul (n:ℝ)).add hp).const_mul (2*k))
    convert hd using 1
    · ext z;dsimp [F]; ring
    dsimp [D]
    field_simp
    ring
  have mono : MonotoneOn F (Set.Ici 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=D) (convex_Ici 1)
    · exact fun u hu => (deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (deriv u (interior_subset hu)).hasDerivWithinAt
    · intro u hu
      have h1 : 1≤u := interior_subset hu
      have hp := one_le_pow₀ h1 (n:=n)
      have z : 1≤u^n*u := one_le_mul_of_one_le_of_one_le hp h1
      exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (one_div_le_one_div_of_le
        (by norm_num) z |>.trans (by norm_num)))) (sub_nonneg.mpr (hk u h1))
  have q := mono (show (1:ℝ)∈Set.Ici 1 from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [F,one_pow,div_one] at q
  linarith

private theorem aux423 {ι : Type} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s,0<a i) (h : ∏ i ∈ s,a i=1)
    (k : ℝ) (hk : ∀ u : ℝ,1≤u → k≤u+1/u^(s.card-1)) :
    2*k*((∑ i ∈ s,a i)-s.card) ≤ (∑ i ∈ s,(a i)^2)-s.card := by
  classical
  induction s using Finset.strongInductionOn generalizing a k
  rename_i s ih
  rcases s.eq_empty_or_nonempty with e|e
  · simp [e]
  obtain ⟨i,hi,hm⟩ := s.exists_min_image a e
  let S := s.erase i
  let n := S.card
  have hn : s.card=n+1 := (Finset.card_erase_add_one hi).symm
  rw [← Finset.sum_erase_add _ _ hi,← Finset.sum_erase_add _ _ hi,hn,Nat.cast_succ]
  rw [hn,Nat.add_sub_cancel] at hk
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
  have kp (u : ℝ) (hu : 1≤u) : k/t ≤ u+1/u^(S.card-1) := by
    have hu0 : 0<u := by linarith
    have w : 1/u^n≤1/u^(S.card-1) := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hu (Nat.sub_le n 1))
    rw [div_le_iff₀ tp]
    exact le_trans ((hk u hu).trans (add_le_add_left w _))
      (le_mul_of_one_le_right (by positivity) ht1)
  have hp := mul_le_mul_of_nonneg_right (ih S (Finset.erase_ssubset hi) b b0 b1 (k/t) kp)
    (sq_nonneg t)
  have id (j) : a j=t*b j := by dsimp [b];field_simp
  have es (r : ℕ) : (∑ j ∈ s.erase i,(a j)^r) = t^r*(∑ j ∈ S,(b j)^r) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun j _ => by rw [id j,mul_pow])
  have e1 := es 1
  simp only [pow_one] at e1
  rw [e1,es 2,x1]
  rw [show S.card=n from rfl] at hp
  have hh : 2*(k/t)*((∑ i ∈ S,b i)-n)*t^2=2*k*((∑ i ∈ S,b i)-n)*t := by
    field_simp;ring
  rw [hh] at hp
  linarith only [hp,step423 n nn k hk t ht1]

theorem ex423 {n : ℕ} (hn : 2≤n) (a : Fin n → ℝ) (ha : ∀ i,0<a i) (h : ∏ i,a i=1) :
    2*(n:ℝ)/(n-1)*((n:ℝ)-1)^(1/(n:ℝ))*((∑ i,a i)-n) ≤ (∑ i,(a i)^2)-n := by
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  have nm : (0:ℝ)<n-1 := by linarith
  have np : (0:ℝ)<n := by linarith
  let r := ((n:ℝ)-1)^(1/(n:ℝ))
  have rp : 0<r := by dsimp [r]; positivity
  have rn : r^n=(n:ℝ)-1 := by
    dsimp [r]
    rw [one_div,Real.rpow_inv_natCast_pow nm.le (by omega)]
  let k := (n:ℝ)/(n-1)*r
  have hk (u : ℝ) (hu : 1≤u) : k≤u+1/u^(n-1) := by
    have up : 0<u := by linarith
    have b := bern (r/u-1) (by linarith [show 0≤r/u by positivity]) n
    rw [add_sub_cancel,div_pow,rn] at b
    have z := mul_le_mul_of_nonneg_right b up.le
    have h1 : (1+(n:ℝ)*(r/u-1))*u=u+n*(r-u) := by field_simp
    have h2 : ((n:ℝ)-1)/u^n*u=((n:ℝ)-1)*(1/u^(n-1)) := by
      rw [show u^n=u^(n-1)*u by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1≤n)]]
      field_simp;ring
    rw [h1,h2] at z
    dsimp [k]
    rw [div_mul_eq_mul_div,div_le_iff₀ nm]
    linarith
  have q := aux423 univ a (fun i _ => ha i) h k (by simpa using hk)
  simp only [card_univ,Fintype.card_fin] at q
  rw [show 2*(n:ℝ)/(n-1)*r=2*k by dsimp [k]; ring]
  exact q

theorem prac47 {n : ℕ} (hn : 4≤n) (a : Fin n → ℝ) (ha : ∀ i,0<a i) (h : ∏ i,a i=1) :
    (2*(n:ℝ)+2)*(∑ i,a i) ≤ ((n:ℝ)-1)*(∑ i,(a i)^2)+n*(n+3) := by
  have hn' : (4:ℝ)≤n := by exact_mod_cast hn
  have nm : (0:ℝ)<n-1 := by linarith
  have np : (0:ℝ)<n := by linarith
  have e3 : exp 1 < 3 := by
    have z := Real.add_one_le_exp (-(1/6))
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at z
    have q := pow_le_pow_left₀ (Real.exp_pos _).le (show exp (1/6)≤6/5 by linarith) 6
    rw [← Real.exp_nat_mul] at q
    norm_num at q
    linarith
  let r := ((n:ℝ)-1)^(1/(n:ℝ))
  have rp : 0<r := by dsimp [r]; positivity
  have rn : r^n=(n:ℝ)-1 := by
    dsimp [r]
    rw [one_div,Real.rpow_inv_natCast_pow nm.le (by omega)]
  have rr : 1/(n:ℝ)+1≤r := by
    by_contra h1
    have rr' : r≤1/(n:ℝ)+1 := (lt_of_not_ge h1).le
    have q := pow_le_pow_left₀ rp.le (rr'.trans (Real.add_one_le_exp _)) n
    rw [rn,← Real.exp_nat_mul,mul_div_cancel₀ _ np.ne'] at q
    linarith
  have q := Finset.sum_le_sum (s:=univ) (fun i _ => Real.log_le_sub_one_of_pos (ha i))
  rw [← Real.log_prod _ _ (fun i _ => (ha i).ne'),h,Real.log_one,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at q
  have l := mul_le_mul_of_nonneg_right rr np.le
  rw [add_mul,div_mul_cancel₀ _ np.ne'] at l
  have m := ex423 (by omega : 2≤n) a ha h
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ nm] at m
  change 2*(n:ℝ)*r*((∑ i,a i)-n)≤_ at m
  linarith only [m,mul_le_mul_of_nonneg_right l q]

end V34

#print axioms V34.ex423
#print axioms V34.prac47
