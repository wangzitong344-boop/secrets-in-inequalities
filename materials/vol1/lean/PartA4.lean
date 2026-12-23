import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
open Finset
namespace VolOneA



private theorem replaceSum {n : ℕ} (P : ℝ → Prop) (u F : ℝ → ℝ)
    (zero : ∀ x, P x → u x = 0 → F x ≤ 0)
    (pair : ∀ x y, P x → P y → u x ≤ 0 → 0 ≤ u y →
      ∃ z, P z ∧ u z = u x+u y ∧ F x+F y ≤ F z)
    (s : Finset (Fin n)) (a : Fin n → ℝ) (ha : ∀ i ∈ s, P (a i)) (h : ∑ i ∈ s, u (a i)=0) :
    ∑ i ∈ s, F (a i) ≤ 0 := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|hs
    · simp [e]
    obtain ⟨i,hi,hx⟩ : ∃ i ∈ s, u (a i) ≤ 0 :=
      exists_le_of_sum_le (g := fun _ => (0 : ℝ)) hs (by simp [h])
    obtain ⟨j,hj,hy⟩ : ∃ j ∈ s, 0 ≤ u (a j) :=
      exists_le_of_sum_le (f := fun _ => (0 : ℝ)) hs (by simp [h])
    rw [←sum_erase_add _ _ hi] at h ⊢
    by_cases he : j=i
    · subst j
      have h₀ := le_antisymm hx hy
      rw [h₀,add_zero] at h
      exact add_nonpos (ih _ (erase_ssubset hi) a (fun l hl => ha l (mem_of_mem_erase hl)) h)
        (zero _ (ha i hi) h₀)
    have hj' := mem_erase.mpr ⟨he,hj⟩
    obtain ⟨z,hz,hu,hF⟩ := pair _ _ (ha i hi) (ha j hj) hx hy
    let b := fun l => if l=j then z else a l
    have hb (l) (hl : l ∈ s.erase i) : P (b l) := by
      unfold b
      split
      · exact hz
      · exact ha l (mem_of_mem_erase hl)
    have eq (f : ℝ → ℝ) : ∑ l ∈ s.erase i, f (b l) =
        (∑ l ∈ (s.erase i).erase j, f (a l))+f z := by
      rw [←sum_erase_add _ _ hj']
      congr 1
      · apply sum_congr rfl
        intro l hl
        simp [b,(mem_erase.mp hl).1]
      · simp [b]
    rw [←sum_erase_add _ _ hj'] at h ⊢
    have h' := ih _ (erase_ssubset hi) b hb (by rw [eq u]; linarith)
    rw [eq F] at h'
    linarith

theorem ex411 {n : ℕ} (hn : 0<n) (a : Fin n → ℝ) (ha : ∀ i, 0<a i) (hb : ∀ i, a i ≤ 1) :
    ∑ i, 1/(1+a i) ≤ (n:ℝ)/(1+(∏ i, a i)^((n:ℝ)⁻¹)) := by
  let m := (∏ i, a i)^((n:ℝ)⁻¹)
  have hp : 0 < ∏ i, a i := prod_pos fun i _ => ha i
  have hm : 0<m := by unfold m; positivity
  have hM : m ≤ 1 := Real.rpow_le_one hp.le
    (prod_le_one (fun i _ => (ha i).le) (fun i _ => hb i)) (by positivity)
  let u := fun x => Real.log x - Real.log m
  let F := fun x => 1/(1+x) - 1/(1+m)
  let P := fun x : ℝ => 0<x ∧ x≤1
  have zero (x) (hx : P x) (h : u x = 0) : F x ≤ 0 := by
    have e := (Real.log_le_log_iff hm hx.1).mp (by unfold u at h; linarith)
    exact sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  have pair (x y) (hx : P x) (hy : P y) (h : u x ≤ 0) (j : 0 ≤ u y) :
      ∃ z, P z ∧ u z = u x+u y ∧ F x+F y ≤ F z := by
    obtain ⟨hx,hx'⟩ := hx
    obtain ⟨hy,hy'⟩ := hy
    have l := (Real.log_le_log_iff hx hm).mp (sub_nonpos.mp h)
    have r := (Real.log_le_log_iff hm hy).mp (sub_nonneg.mp j)
    refine ⟨x*y/m,⟨by positivity,(div_le_iff₀ hm).mpr (by nlinarith)⟩,?_,?_⟩
    · unfold u
      rw [Real.log_div (by positivity) hm.ne',Real.log_mul hx.ne' hy.ne']
      ring
    · have goal : 1/(1+x)+1/(1+y) ≤ 1/(1+x*y/m)+1/(1+m) := by
        rw [div_add_div _ _ (by positivity) (by positivity),
          div_add_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        field_simp
        rw [div_le_div_iff_of_pos_right hm]
        linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r))
          (show 0 ≤ 1-x*y by nlinarith)]
      unfold F
      linarith
  have e : ∑ i, u (a i) = 0 := by
    unfold u
    rw [sum_sub_distrib,←Real.log_prod _ _ (fun i _ => (ha i).ne'),sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,←Real.log_pow,show m^n=∏ i,a i from
        Real.rpow_inv_natCast_pow hp.le hn.ne',sub_self]
  have g := replaceSum P u F zero pair univ a (fun i _ => ⟨ha i,hb i⟩) e
  unfold F at g
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_div_assoc,mul_one] at g
  exact sub_nonpos.mp g

theorem ex412 {n : ℕ} (hn : 0<n) (a : Fin n → ℝ) (ha : ∀ i, 1/2<a i)
    (hb : ∀ i, a i ≤ 1) (hc : ∃ i, a i < 1) :
    (∏ i, (1-a i))/((n:ℝ)-∑ i,a i)^n ≤ (∏ i,a i)/(∑ i,a i)^n := by
  haveI : NeZero n := ⟨hn.ne'⟩
  have ha' (i) : 0 < a i := by linarith [ha i]
  have hs : 0 < ∑ i, a i := sum_pos (fun i _ => ha' i) univ_nonempty
  have ht : 0 < (n:ℝ)-∑ i,a i := by
    obtain ⟨i,hi⟩ := hc
    have h := sum_lt_sum (s := univ) (f := a) (g := fun _ => (1:ℝ)) (fun j _ => hb j)
      ⟨i,mem_univ _,hi⟩
    simpa using sub_pos.mpr h
  have hp : 0 < ∏ i,a i := prod_pos fun i _ => ha' i
  by_cases hh : ∃ i, a i=1
  · obtain ⟨i,hi⟩ := hh
    rw [prod_eq_zero (mem_univ i) (by simp [hi] : 1-a i=0),zero_div]
    positivity
  have hb' (i) : a i < 1 := lt_of_le_of_ne (hb i) (fun h => hh ⟨i,h⟩)
  have hq : 0 < ∏ i,(1-a i) := prod_pos fun i _ => sub_pos.mpr (hb' i)
  let m := (∑ i,a i)/(n:ℝ)
  have hn' : 0<(n:ℝ) := by positivity
  have hm : 0<m := by unfold m; positivity
  have hM : 0<1-m := by unfold m; rw [sub_pos,div_lt_iff₀ hn']; linarith
  let u := fun x => x-m
  let G := fun x => Real.log (1-x)-Real.log x
  let F := fun x => G x-G m
  let P := fun x : ℝ => 1/2<x ∧ x<1
  have zero (x) (_ : P x) (h : u x = 0) : F x ≤ 0 := by
    simp [F,show x=m from sub_eq_zero.mp h]
  have pair (x y) (hx : P x) (hy : P y) (h : u x ≤ 0) (j : 0 ≤ u y) :
      ∃ z, P z ∧ u z = u x+u y ∧ F x+F y ≤ F z := by
    obtain ⟨hx,hx'⟩ := hx
    obtain ⟨hy,hy'⟩ := hy
    unfold u at *
    let z := x+y-m
    have hz : P z := by unfold P z; constructor <;> linarith
    refine ⟨z,hz,by unfold z; ring,?_⟩
    have hx0 : 0<x := by linarith
    have hy0 : 0<y := by linarith
    have hz0 : 0<z := by unfold z; linarith
    have h₁ : 0<1-x := by linarith
    have h₂ : 0<1-y := by linarith
    have h₃ : 0<1-z := sub_pos.mpr hz.2
    have E : (1-x)*(1-y)*z*m ≤ (1-z)*(1-m)*x*y := by
      unfold z
      linarith only [mul_nonneg (mul_nonneg (neg_nonneg.mpr h) j)
        (show 0≤x+y-1 by linarith)]
    have L := Real.log_le_log (by positivity) E
    repeat rw [Real.log_mul (by positivity) (by positivity)] at L
    unfold F G
    linarith
  have e : ∑ i, u (a i) = 0 := by
    unfold u m
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hn'.ne',sub_self]
  have g := replaceSum P u F zero pair univ a (fun i _ => ⟨ha i,hb' i⟩) e
  unfold F G at g
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←Real.log_prod _ (fun i => 1-a i) (fun i _ => (sub_pos.mpr (hb' i)).ne'),
    ←Real.log_prod _ a (fun i _ => (ha' i).ne')] at g
  rw [←Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_div hq.ne' (by positivity),Real.log_div hp.ne' (by positivity),
    Real.log_pow,Real.log_pow]
  have e₁ : (n:ℝ)-∑ i,a i = (n:ℝ)*(1-m) := by unfold m; field_simp
  have e₂ : (∑ i,a i)=(n:ℝ)*m := by unfold m; field_simp
  rw [e₁,e₂,Real.log_mul hn'.ne' hM.ne',Real.log_mul hn'.ne' hm.ne']
  linarith



private lemma rootTangent (s x d : ℝ) (hs : 0<s) (hx : 0≤x) (hd : 0<d) :
    x*(3*s^2-d) ≤ 2*s^3*(x/Real.sqrt d) := by
  have h : 0<Real.sqrt d := by positivity
  rw [←mul_div_assoc,le_div_iff₀ h]
  have e := mul_nonneg hx (mul_nonneg (sq_nonneg (s-Real.sqrt d))
    (show 0 ≤ 2*s+Real.sqrt d by positivity))
  have g := congrArg (fun t : ℝ => x*Real.sqrt d*t) (Real.sq_sqrt hd.le)
  linear_combination e + g

theorem ex413 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    1 ≤ a/Real.sqrt (a^2+8*b*c)+b/Real.sqrt (b^2+8*a*c)+c/Real.sqrt (c^2+8*a*b) := by
  let s := a+b+c
  have hs : 0<s := by unfold s; positivity
  apply le_of_mul_le_mul_left _ (show 0<2*s^3 by positivity)
  have h : a*(3*s^2-(a^2+8*b*c))+b*(3*s^2-(b^2+8*a*c))+c*(3*s^2-(c^2+8*a*b)) ≥ 2*s^3 := by
    unfold s
    linarith only [show 0≤a*(b-c)^2+b*(c-a)^2+c*(a-b)^2 by positivity]
  have u := rootTangent s a (a^2+8*b*c) hs ha.le (by positivity)
  have v := rootTangent s b (b^2+8*a*c) hs hb.le (by positivity)
  have w := rootTangent s c (c^2+8*a*b) hs hc.le (by positivity)
  linear_combination u + v + w + h

theorem ex416 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    1 ≤ a/Real.sqrt (4*b^2+b*c+4*c^2)+b/Real.sqrt (4*c^2+c*a+4*a^2)+c/Real.sqrt (4*a^2+a*b+4*b^2) := by
  let s := a+b+c
  have hs : 0<s := by unfold s; positivity
  apply le_of_mul_le_mul_left _ (show 0<2*s^3 by positivity)
  have aux (x y z : ℝ) (hx : 0≤x) (h : 0<y+z) :
      x*(3*s^2-(4*y^2+y*z+4*z^2)) ≤ 2*s^3*(x/Real.sqrt (4*y^2+y*z+4*z^2)) := by
    apply rootTangent _ _ _ hs hx
    nlinarith [sq_pos_of_pos h,sq_nonneg (y-z)]
  have schur : 0 ≤ a^3+b^3+c^3+3*a*b*c-(a*b*(a+b)+b*c*(b+c)+c*a*(c+a)) := by
    have w (x y z : ℝ) (hx : 0≤x) (h : x≤y) (j : x≤z) :
        0 ≤ x^3+y^3+z^3+3*x*y*z - (x*y*(x+y)+y*z*(y+z)+z*x*(z+x)) := by
      linarith only [mul_nonneg (mul_nonneg hx (sub_nonneg.mpr h)) (sub_nonneg.mpr j),
        mul_nonneg (sq_nonneg (y-z)) (show 0 ≤ y+z-x by linarith)]
    rcases le_total a b with h|h
    · rcases le_total a c with j|j
      · exact w a b c ha h j
      · linarith only [w c a b hc j (j.trans h)]
    · rcases le_total b c with j|j
      · linarith only [w b c a hb j h]
      · linarith only [w c a b hc (j.trans h) j]
  unfold s at *
  linarith only [aux a b c ha hbc,aux b c a hb hca,aux c a b hc hab,schur]

theorem ex414 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hs : a+b+c+d=4) :
    8/((a+c)*(b+d)) ≤ a/(b^2+b)+b/(c^2+c)+c/(d^2+d)+d/(a^2+a) := by
  let p := (a+c)*(b+d)
  have hp : 0<p := by unfold p; positivity
  have hmax : p ≤ 4 := by unfold p; nlinarith [sq_nonneg (a+c-(b+d)),congrArg (fun t : ℝ => t^2) hs]
  have aux (x y : ℝ) (hx : 0<x) (hy : 0<y) :
      x*(8*p-16*y) ≤ p^2*(x/y) := by
    rw [←mul_div_assoc,le_div_iff₀ hy]
    linarith only [mul_nonneg hx.le (sq_nonneg (p-4*y)),show 0≤x*p^2 by positivity]
  have aux' (x y : ℝ) (hx : 0<x) (hy : 0<y) :
      2*(x/y)+x*(1-y) ≤ 4*(x/(y^2+y)) := by
    rw [←mul_div_assoc,div_add' _ _ _ hy.ne',←mul_div_assoc,
      div_le_div_iff₀ hy (by positivity)]
    linarith only [show 0≤x*y*(y-1)^2*(y+2) by positivity]
  have g : 16/p ≤ a/b+b/c+c/d+d/a := by
    rw [div_le_iff₀ hp]
    apply le_of_mul_le_mul_left _ hp
    have h₁ : p*(a+b+c+d)=4*p := by rw [hs,mul_comm]
    have h₂ : a*b+b*c+c*d+d*a=p := by unfold p; ring
    linarith only [aux a b ha hb,aux b c hb hc,aux c d hc hd,aux d a hd ha,h₁,h₂]
  change 8/p ≤ _
  have g' : 16/p=2*(8/p) := by ring
  unfold p at *
  linarith only [aux' a b ha hb,aux' b c hb hc,aux' c d hc hd,aux' d a hd ha,hs,hmax,g,g']


private theorem sqrtBound (a x y z k : ℝ) (ha : 0 ≤ a) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    2*k*Real.sqrt (a/x)*(x*y*z) ≤ k^2*a*z + y*(x*y*z) := by
  have e := mul_nonneg (sq_nonneg (k*Real.sqrt (a/x)-y)) (mul_pos hx hz).le
  have h := (eq_div_iff hx.ne').mp (Real.sq_sqrt (div_nonneg ha hx.le))
  linear_combination e + k^2*z*h

theorem ex415 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    Real.sqrt (a/(a+b))+Real.sqrt (b/(b+c))+Real.sqrt (c/(c+a)) ≤ 3/Real.sqrt 2 := by
  let s := a+b+c
  let d := (a+b)*(b+c)*(c+a)
  let k := 2*Real.sqrt 2*s/3
  have hs : 0<s := by unfold s; positivity
  have hd : 0<d := by unfold d; positivity
  have hk : 0<k := by unfold k; positivity
  have hk2 : k^2=8*s^2/9 := by
    unfold k
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    ring
  have h : 8*s*(a*b+b*c+c*a) ≤ 9*d := by
    unfold d s
    linarith only [show 0≤a*(b-c)^2+b*(c-a)^2+c*(a-b)^2 by positivity]
  have ht : k^2*(a*(b+c)+b*(c+a)+c*(a+b)) ≤ 2*s*d := by
    rw [hk2]
    linear_combination (2*s/9) * h
  apply le_of_mul_le_mul_left _ (show 0<2*k*d by positivity)
  have e : 2*k*d*(3/Real.sqrt 2) = 4*s*d := by unfold k; field_simp; ring
  rw [e]
  have u := sqrtBound a (a+b) (c+a) (b+c) k ha.le (by positivity) (by positivity) (by positivity)
  have v := sqrtBound b (b+c) (a+b) (c+a) k hb.le (by positivity) (by positivity) (by positivity)
  have w := sqrtBound c (c+a) (b+c) (a+b) k hc.le (by positivity) (by positivity) (by positivity)
  unfold d s at *
  linear_combination u + v + w + ht

theorem ex417 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    Real.sqrt (a/(4*a+4*b+c))+Real.sqrt (b/(4*b+4*c+a))+Real.sqrt (c/(4*c+4*a+b)) ≤ 1 := by
  let s := a+b+c
  let d := (4*a+4*b+c)*(4*b+4*c+a)*(4*c+4*a+b)
  let k := 9*s
  have hs : 0<s := by unfold s; positivity
  have hd : 0<d := by unfold d; positivity
  have hk : 0<k := by unfold k; positivity
  have h : k*(a*(4*b+4*c+a)+b*(4*c+4*a+b)+c*(4*a+4*b+c)) ≤ d := by
    unfold k s d
    have h₁ : 3*(a*b+b*c+c*a) ≤ (a+b+c)^2 := by
      linarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
    have h₂ : 27*a*b*c ≤ (a+b+c)^3 := by
      linarith only [show 0≤a*(b-c)^2+b*(c-a)^2+c*(a-b)^2 by positivity,
        mul_le_mul_of_nonneg_left h₁ (show 0 ≤ a+b+c by positivity)]
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ a+b+c by positivity)]
  apply le_of_mul_le_mul_left _ (show 0<2*k*d by positivity)
  have u := sqrtBound a (4*a+4*b+c) (4*c+4*a+b) (4*b+4*c+a) k ha.le (by positivity) (by positivity) (by positivity)
  have v := sqrtBound b (4*b+4*c+a) (4*a+4*b+c) (4*c+4*a+b) k hb.le (by positivity) (by positivity) (by positivity)
  have w := sqrtBound c (4*c+4*a+b) (4*b+4*c+a) (4*a+4*b+c) k hc.le (by positivity) (by positivity) (by positivity)
  have g := mul_le_mul_of_nonneg_left h hk.le
  unfold d k s at *
  linear_combination u + v + w + g



private noncomputable def V (x : ℝ) := 2*x^2-3*x+2+9/(x+1)
private theorem Vmono (x y : ℝ) (hy : 0<y) (h : y≤x) (hy1 : y≤1) (ht : x^2+y^2≤3) :
    V x ≤ V y := by
  have hx : 0<x := hy.trans_le h
  have h₁ : x+y ≤ 29/12 := by
    by_contra! hh
    have h₂ : 0 ≤ (x-17/12)^2+(y-1)^2 := by positivity
    nlinarith
  have h₂ : (x+1)*(y+1) ≤ 29/6 := by nlinarith
  have h₃ : (2*(x+y)-3)*((x+1)*(y+1)) ≤ 9 := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0≤(x+1)*(y+1) by positivity),h₂]
  unfold V
  rw [add_div' _ _ _ (by positivity),add_div' _ _ _ (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₃)]

private theorem Vsum (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hs : a^2+b^2+c^2=3) :
    (a^2-1)*V a+(b^2-1)*V b+(c^2-1)*V c ≤ 0 := by
  have ord (x y z : ℝ) (hz : 0<z) (h : z≤y) (j : y≤x) (e : x^2+y^2+z^2=3) :
      (x^2-1)*V x+(y^2-1)*V y+(z^2-1)*V z ≤ 0 := by
    have hx1 : 1 ≤ x := by nlinarith
    have hz1 : z ≤ 1 := by nlinarith
    have g := Vmono x z hz (h.trans j) hz1 (by nlinarith)
    have u := Vmono y z hz h hz1 (by nlinarith)
    rcases le_total y 1 with t|t
    · have v := Vmono x y (hz.trans_le h) j t (by nlinarith)
      have v₁ := mul_le_mul_of_nonneg_left v (show 0 ≤ x^2-1 by nlinarith)
      have v₂ := mul_le_mul_of_nonneg_left u (show 0 ≤ 1-z^2 by nlinarith)
      linear_combination V y * e + v₁ + v₂
    · have v₁ := mul_le_mul_of_nonneg_left g (show 0 ≤ x^2-1 by nlinarith)
      have v₂ := mul_le_mul_of_nonneg_left u (show 0 ≤ y^2-1 by nlinarith)
      linear_combination V z * e + v₁ + v₂
  rcases le_total a b with h|h <;> rcases le_total b c with j|j <;> rcases le_total a c with t|t
  all_goals first
    | exact ord a b c hc j h hs
    | linarith only [ord c b a ha h j (by linarith)]
    | linarith only [ord c a b hb h t (by linarith)]
    | linarith only [ord b c a ha t j (by linarith)]
    | linarith only [ord a c b hb j t (by linarith)]
    | linarith only [ord b a c hc t h (by linarith)]

theorem ex418 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hs : a^2+b^2+c^2=3) :
    Real.sqrt (a/(a^2+b^2+1))+Real.sqrt (b/(b^2+c^2+1))+Real.sqrt (c/(c^2+a^2+1)) ≤ Real.sqrt 3 := by
  let d := (a^2+b^2+1)*(b^2+c^2+1)*(c^2+a^2+1)
  let k := 3*Real.sqrt 3
  have hd : 0<d := by unfold d; positivity
  have hk : 0<k := by unfold k; positivity
  have et (x : ℝ) (hx : 0<x) : (x^2-1)*V x = 2*x^4-3*x^3+12*x-11 := by
    unfold V; field_simp; ring
  have h := Vsum a b c ha hb hc hs
  rw [et a ha,et b hb,et c hc] at h
  have h₁ : a^2*b^2*c^2 ≤ 1 := by
    have e : 27*(a^2*b^2*c^2) ≤ (a^2+b^2+c^2)^3 := by
      have f : 3*(a^2*b^2+b^2*c^2+c^2*a^2) ≤ (a^2+b^2+c^2)^2 := by
        linarith only [sq_nonneg (a^2-b^2),sq_nonneg (b^2-c^2),sq_nonneg (c^2-a^2)]
      linarith only [show 0≤a^2*(b^2-c^2)^2+b^2*(c^2-a^2)^2+c^2*(a^2-b^2)^2 by positivity,
        mul_le_mul_of_nonneg_left f (show 0 ≤ a^2+b^2+c^2 by positivity)]
    rw [hs] at e
    linarith
  have eq : d = 34-a^2*b^2*c^2-2*(a^4+b^4+c^4) := by
    unfold d
    rw [show a^2+b^2+1=4-c^2 by linarith,show b^2+c^2+1=4-a^2 by linarith,
      show c^2+a^2+1=4-b^2 by linarith]
    linarith only [hs,congrArg (fun x : ℝ => x^2) hs]
  have g : 3*(a*(b^2+c^2+1)+b*(c^2+a^2+1)+c*(a^2+b^2+1)) ≤ d := by
    rw [show a^2+b^2+1=4-c^2 by linarith,show b^2+c^2+1=4-a^2 by linarith,
      show c^2+a^2+1=4-b^2 by linarith]
    linarith
  have u := sqrtBound a (a^2+b^2+1) (c^2+a^2+1) (b^2+c^2+1) k ha.le (by positivity) (by positivity) (by positivity)
  have v := sqrtBound b (b^2+c^2+1) (a^2+b^2+1) (c^2+a^2+1) k hb.le (by positivity) (by positivity) (by positivity)
  have w := sqrtBound c (c^2+a^2+1) (b^2+c^2+1) (a^2+b^2+1) k hc.le (by positivity) (by positivity) (by positivity)
  have e : k^2=27 := by unfold k; rw [mul_pow,Real.sq_sqrt (by norm_num)]; norm_num
  rw [e] at u v w
  apply le_of_mul_le_mul_left _ (show 0<2*k*d by positivity)
  rw [show 2*k*d*Real.sqrt 3=18*d by unfold k; linear_combination 6*d*Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have h₂ : ((c^2+a^2+1)+(a^2+b^2+1)+(b^2+c^2+1))*d=9*d := by
    rw [show ((c^2+a^2+1)+(a^2+b^2+1)+(b^2+c^2+1))=9 by linarith]
  unfold d at *
  linear_combination u + v + w + 9*g + h₂


end VolOneA

#print axioms VolOneA.ex411
#print axioms VolOneA.ex412
#print axioms VolOneA.ex413
#print axioms VolOneA.ex416
#print axioms VolOneA.ex414
#print axioms VolOneA.ex415
#print axioms VolOneA.ex417
#print axioms VolOneA.ex418
