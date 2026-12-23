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
namespace VLast13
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

private theorem harmonic {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (h : ∑ i, x i = (n:ℝ)) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ (∑ i,(x i)^2) = n*(1+((n:ℝ)-1)*t^2) ∧
      (n:ℝ)*(n-1)*t^2 ≤ (1-t)*(1+(n-1)*t)*((∑ i,1/x i)-n) := by
  have hN : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have h1 : (0:ℝ)<n-1 := by linarith
  let Q := ∑ i,(x i)^2
  have hq : (n:ℝ) ≤ Q := by
    have hu := sum_nonneg (s:=univ) (fun i _ => sq_nonneg (x i-1))
    simp only [sub_sq,mul_one,sum_add_distrib,sum_sub_distrib,← mul_sum,h,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_fin] at hu
    dsimp [Q]
    linarith only [hu]
  have hq' : Q < (n:ℝ)^2 := by
    have each (i : Fin n) : (x i)^2 < (n:ℝ)*x i := by
      have hi : (univ.erase i).Nonempty := by
        rw [← card_pos,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
        omega
      have hp := sum_pos (s:=univ.erase i) (fun j _ => hx j) hi
      rw [sum_erase_eq_sub (mem_univ i),h] at hp
      rw [sq]
      exact mul_lt_mul_of_pos_right (sub_pos.mp hp) (hx i)
    have hu : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
    have hh := sum_lt_sum_of_nonempty hu (fun i _ => each i)
    rw [← mul_sum,h,← sq] at hh
    exact hh
  let t := √((Q-n)/((n:ℝ)*(n-1)))
  have ht : 0≤t := Real.sqrt_nonneg _
  have he : Q = n*(1+((n:ℝ)-1)*t^2) := by
    have hh : t^2 = (Q-n)/((n:ℝ)*(n-1)) :=
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hq) (by positivity))
    rw [eq_div_iff (by positivity)] at hh
    linarith only [hh]
  have ht1 : t<1 := by
    by_contra! hh
    have h2 : 0 ≤ t^2-1 := by nlinarith
    linarith only [hq', he, mul_nonneg (show 0≤(n:ℝ)*(n-1) by positivity) h2]
  refine ⟨t,ht,ht1,he,?_⟩
  let m := 1-t
  let M := 1+((n:ℝ)-1)*t
  have hm : 0<m := sub_pos.mpr ht1
  have bound (i : Fin n) : x i ≤ M := by
    have hu := sum_nonneg (s:=univ.erase i) (fun j _ => sq_nonneg (x j-m))
    rw [sum_erase_eq_sub (mem_univ i)] at hu
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,h,sum_const,nsmul_eq_mul,
      card_univ,Fintype.card_fin] at hu
    change (∑ i,(x i)^2) = _ at he
    rw [he] at hu
    by_contra! hh
    have hgt : 0 < (x i-M)*(x i-M+2*n*t) :=
      mul_pos (sub_pos.mpr hh) (add_pos_of_pos_of_nonneg (sub_pos.mpr hh) (by positivity))
    dsimp [m] at hu
    dsimp [M] at hgt
    linarith only [hu,hgt]
  have each (i : Fin n) :
      0 ≤ m^2*M*(1/x i) - (2*m*M+m^2) + (2*m+M)*x i - (x i)^2 := by
    apply nonneg_of_mul_nonneg_left _ (hx i)
    have hxi := hx i
    convert (show 0 ≤ (x i-m)^2*(M-x i) from mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (bound i))) using 1
    field_simp
    ring
  have hu := sum_nonneg (s:=univ) (fun i _ => each i)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,h,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin] at hu
  change (∑ i,(x i)^2) = _ at he
  rw [he] at hu
  apply le_of_mul_le_mul_left _ hm
  dsimp [m,M] at *
  linarith only [hu]

private theorem pathBound {n : ℕ} (hn : 2≤n) (p : ℝ) (hp : 0<p)
    (hp2 : p^2=(n:ℝ)-1) (y : Fin n → ℝ) (hy : ∀ i,0<y i) (h : ∑ i,y i=(n:ℝ)) :
    2*p*((∑ i,(y i)^2)-n) ≤ (∑ i,(y i)^2)*((∑ i,1/y i)-n) := by
  obtain ⟨t,ht,ht1,he,hh⟩ := harmonic hn y hy h
  have h1 : (0:ℝ)<n-1 := by rw [← hp2];positivity
  have hd : 0 < (1-t)*(1+((n:ℝ)-1)*t) :=
    mul_pos (sub_pos.mpr ht1) (by positivity)
  have hpos : 0 ≤ (∑ i,1/y i)-(n:ℝ) :=
    nonneg_of_mul_nonneg_right ((show 0 ≤ (n:ℝ)*(n-1)*t^2 by positivity).trans hh) hd
  have hb : 2*p*((1-t)*(1+((n:ℝ)-1)*t)) ≤ ∑ i,(y i)^2 := by
    rw [he,← hp2,show (n:ℝ)=p^2+1 by linarith]
    linarith only [sq_nonneg (p-1-p*(p+1)*t)]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb hpos)
  rw [mul_assoc (2*p)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hh,he]

theorem prac49 {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) (hx : ∀ i,0≤x i)
    (h : ∑ i,x i=(n:ℝ)) :
    (∏ i,x i)^(1/√((n:ℝ)-1))*(∑ i,(x i)^2) ≤ n := by
  have hN : (2:ℝ)≤n := by exact_mod_cast hn
  have hn1 : (0:ℝ)<n-1 := by linarith
  have hn0 : (0:ℝ)<n := by linarith
  let p := √((n:ℝ)-1)
  have hp : 0<p := by dsimp [p]; positivity
  have hp2 : p^2=(n:ℝ)-1 := Real.sq_sqrt hn1.le
  by_cases hx' : ∀ i,0<x i
  swap
  · push_neg at hx'
    obtain ⟨i,hi⟩ := hx'
    rw [prod_eq_zero (mem_univ i) (le_antisymm hi (hx i)), Real.zero_rpow (by positivity),zero_mul]
    exact hn0.le
  let y := fun (s : ℝ) i => 1+s*(x i-1)
  let Q := fun s => ∑ i,(y s i)^2
  let F := fun s => (∑ i, Real.log (y s i))+p*Real.log (Q s)
  let D := fun s => (∑ i,1/y s i*(x i-1))+p*(1/Q s*(∑ i,2*y s i*(x i-1)))
  have hy (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (i : Fin n) : 0<y s i := by
    dsimp [y]
    rcases hs.1.eq_or_lt with h|h
    · rw [← h];norm_num
    linarith only [hs.2,mul_pos h (hx' i)]
  have hy' (s : ℝ) : ∑ i,y s i=(n:ℝ) := by
    simp only [y,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
      card_univ,Fintype.card_fin,h]
    ring
  have hQ (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : 0<Q s :=
    sum_pos (fun i _ => pow_pos (hy s hs i) _) ⟨⟨0,by omega⟩,mem_univ _⟩
  have deriv (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : HasDerivAt F (D s) s := by
    have dy (i : Fin n) : HasDerivAt (fun u => y u i) (x i-1) s := by
      simpa [y] using (hasDerivAt_const s (1:ℝ)).add ((hasDerivAt_id' s).mul_const (x i-1))
    have dy2 (i : Fin n) : HasDerivAt (fun u => (y u i)^2) (2*y s i*(x i-1)) s := by
      convert (dy i).mul (dy i) using 1
      · ext u; simp [sq]
      · dsimp; ring
    have dl (i : Fin n) : HasDerivAt (fun u => Real.log (y u i)) (1/y s i*(x i-1)) s := by
      have hv := (logDeriv37 (y s i) (hy s hs i)).comp s (dy i)
      exact hv
    have dQ : HasDerivAt Q (∑ i,2*y s i*(x i-1)) s :=
      HasDerivAt.sum (A:=fun i u => (y u i)^2) (fun i _ => dy2 i)
    exact (HasDerivAt.sum (A:=fun i u => Real.log (y u i)) (fun i _ => dl i)).add
      (((logDeriv37 _ (hQ s hs)).comp s dQ).const_mul p)
  have hF : AntitoneOn F (Set.Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=D) (convex_Icc _ _)
    · exact fun s hs => (deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (deriv s (interior_subset hs)).hasDerivWithinAt
    intro s hs
    have hsi := interior_subset hs
    rw [interior_Icc] at hs
    have hs0 : 0 < s := hs.1
    have hq := hQ s hsi
    have hi (i : Fin n) : s*(1/y s i*(x i-1)) = 1-1/y s i := by
      have h0 := hy s hsi i
      field_simp
      dsimp [y]; ring
    have hj (i : Fin n) : s*(2*y s i*(x i-1)) = 2*((y s i)^2-y s i) := by dsimp [y]; ring
    have hi' := sum_congr (s₁:=univ) rfl (fun i _ => hi i)
    have hj' := sum_congr (s₁:=univ) rfl (fun i _ => hj i)
    simp only [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hi'
    simp only [← mul_sum,sum_sub_distrib,hy'] at hj'
    have hu := pathBound hn p hp hp2 (y s) (hy s hsi) (hy' s)
    change 2*p*(Q s-n) ≤ Q s*((∑ i,1/y s i)-n) at hu
    change s*_ = 2*(Q s-n) at hj'
    apply nonpos_of_mul_nonpos_right _ (mul_pos hs0 hq)
    dsimp [D]
    rw [show s*Q s*((∑ i,1/y s i*(x i-1))+p*(1/Q s*(∑ i,2*y s i*(x i-1)))) =
      Q s*(s*(∑ i,1/y s i*(x i-1)))+p*(s*(∑ i,2*y s i*(x i-1))) by field_simp;ring,hi',hj']
    linarith only [hu]
  have hv : F 1 ≤ F 0 := hF ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one
  have hq : 0 < ∑ i,(x i)^2 := by
    simpa [Q,y] using hQ 1 ⟨zero_le_one,le_rfl⟩
  simp [F,Q,y] at hv
  have hxp := prod_pos (s:=univ) (fun i _ => hx' i)
  change (∏ i,x i)^(1/p)*(∑ i,(x i)^2) ≤ n
  rw [← Real.log_le_log_iff (by positivity) hn0,Real.log_mul (by positivity) hq.ne',
    Real.log_rpow hxp,Real.log_prod _ _ (fun i _ => (hx' i).ne')]
  field_simp
  rw [div_le_iff₀ hp]
  linarith only [hv]

end VLast13

#print axioms VLast13.prac49
