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
private theorem coeff435 (M a t x : ℝ) (hM : 1≤M) (ha : 1≤a) (ha3 : a^3=M)
    (ht : 0<t) (hx : 0<x) (e : M*t^2+x^2≤M+1) :
    (√(1+3/a)+2*√M/(M+1))*(t*x)≤1+t+x := by
  have mp : 0<M := by linarith
  have ap : 0<a := by linarith
  have h1 : 2*√M/(M+1)*(t*x)≤1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have z := sq_nonneg (√M*t-x)
    rw [sub_sq,mul_pow,Real.sq_sqrt mp.le] at z
    linarith
  have h2 : (1+3/a)*(M+1)≤(a+1)^3 := by
    rw [← ha3]
    have z : 1+3/a=(a+3)/a := by field_simp
    rw [z,div_mul_eq_mul_div,div_le_iff₀ ap]
    nlinarith
  have h3 : (a+1)^3*(t*x)^2 ≤ (M*t^2+x^2)*(t+x)^2 := by
    rw [← ha3]
    linarith only [mul_nonneg (sq_nonneg (a*t-x))
      (show 0≤x^2+2*(a+1)*t*x+a*t^2 by positivity)]
  have h4 : (√(1+3/a)*(t*x))^2≤(t+x)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0<M+1 by positivity)
    linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (t*x)),h3,
      mul_le_mul_of_nonneg_right e (sq_nonneg (t+x))]
  have h5 : √(1+3/a)*(t*x)≤t+x := by nlinarith only [h4,ht,hx]
  linarith only [h1,h5]

private theorem step435 (m t x k : ℝ) (hm : 1≤m) (ht : 0<t) (hx : 0<x)
    (e : m*t^2+x^2=m+1) (hc : k*(t*x)≤1+t+x) :
    k*(m+1-(m*t+x)) ≤ m/t+1/x-(m+1) := by
  have v : 0≤m+1-(m*t+x) := by
    linarith only [mul_nonneg (show 0≤m by linarith) (sq_nonneg (t-1)),sq_nonneg (x-1),e]
  have z : (1+t+x)*(m+1-(m*t+x))=(m/t+1/x-(m+1))*(t*x) := by
    have q : (m/t+1/x-(m+1))*(t*x)=m*x+t-(m+1)*(t*x) := by field_simp;ring
    rw [q];linarith only [e]
  apply le_of_mul_le_mul_right _ (show 0<t*x by positivity)
  rw [← z]
  linarith only [mul_le_mul_of_nonneg_right hc v]

private theorem aux435 {ι : Type} (M : ℝ) (D : ℝ)
    (hc : ∀ (t x : ℝ),0<t → 0<x → M*t^2+x^2≤M+1 → D*(t*x)≤1+t+x)
    (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s,0<a i)
    (h : ∑ i ∈ s,(a i)^2=s.card) (hn : (s.card:ℝ)≤M+1) (k : ℝ) (hk : 0≤k) (kd : k≤D) :
    k*((s.card:ℝ)-∑ i ∈ s,a i) ≤ (∑ i ∈ s,1/a i)-s.card := by
  classical
  induction s using Finset.strongInductionOn generalizing a k
  rename_i s ih
  rcases s.eq_empty_or_nonempty with e|e
  · simp [e]
  obtain ⟨i,hi,hm⟩ := s.exists_max_image (fun i => (a i)^2) e
  let S := s.erase i
  let n := S.card
  have hs : s.card=n+1 := (Finset.card_erase_add_one hi).symm
  rw [← Finset.sum_erase_add _ _ hi,← Finset.sum_erase_add _ _ hi,hs,Nat.cast_succ]
  rw [← Finset.sum_erase_add _ _ hi,hs,Nat.cast_succ] at h
  rw [hs,Nat.cast_succ] at hn
  change (∑ j ∈ S,(a j)^2)+(a i)^2=(n:ℝ)+1 at h
  have xp := ha i hi
  by_cases h0 : n=0
  · have hS : S=∅ := Finset.card_eq_zero.mp h0
    simp [hS,h0] at h
    have x1 : a i=1 := h.resolve_right (by linarith)
    simp [show s.erase i=∅ from hS,h0,x1]
  have np : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have nn : (1:ℝ)≤n := by exact_mod_cast (Nat.pos_of_ne_zero h0 : 1≤n)
  let t := √((∑ j ∈ S,(a j)^2)/(n:ℝ))
  have hS (j) (hj : j∈S) : 0<a j := ha _ (Finset.mem_of_mem_erase hj)
  have sp : 0<∑ j ∈ S,(a j)^2 := sum_pos (fun j hj => pow_pos (hS j hj) _)
    (Finset.card_pos.mp (Nat.pos_of_ne_zero h0 : 0<n))
  have tp : 0<t := Real.sqrt_pos.mpr (div_pos sp np)
  have tt : t^2=(∑ j ∈ S,(a j)^2)/(n:ℝ) := Real.sq_sqrt (by positivity)
  have ht : (n:ℝ)*t^2+(a i)^2=n+1 := by rw [tt,mul_div_cancel₀ _ np.ne']; exact h
  have ht1 : t^2≤1 := by
    have q := sum_le_sum (s:=S) (fun j hj => hm j (Finset.mem_of_mem_erase hj))
    rw [sum_const,nsmul_eq_mul] at q
    change ∑ j ∈ S,(a j)^2 ≤ (n:ℝ)*(a i)^2 at q
    have tx : t^2≤(a i)^2 := by rw [tt,div_le_iff₀ np,mul_comm];exact q
    nlinarith
  let b := fun j => a j/t
  have b0 (j) (hj : j∈S) : 0<b j := div_pos (hS j hj) tp
  have b1 : ∑ j ∈ S,(b j)^2=(n:ℝ) := by
    dsimp [b]
    simp only [div_pow,← Finset.sum_div]
    rw [div_eq_iff (by positivity),tt,mul_div_cancel₀ _ np.ne']
  have hp := ih S (Finset.erase_ssubset hi) b b0 b1 (show (n:ℝ)≤M+1 by linarith)
    (k*t^2) (by positivity) ((mul_le_of_le_one_right hk ht1).trans kd)
  rw [show S.card=n from rfl] at hp
  have hpp := div_le_div_of_nonneg_right hp tp.le
  rw [show k*t^2*((n:ℝ)-∑ j ∈ S,b j)/t=k*t*(n-∑ j ∈ S,b j) by field_simp;ring,
    sub_div] at hpp
  have id (j) : a j=t*b j := by dsimp [b];field_simp
  have es : (∑ j ∈ s.erase i,a j) = t*(∑ j ∈ S,b j) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun j _ => id j)
  have er : (∑ j ∈ s.erase i,1/a j) = (∑ j ∈ S,1/b j)/t := by
    rw [Finset.sum_div]
    exact sum_congr rfl (fun j _ => by rw [id j,div_div,mul_comm])
  have en : M*t^2+(a i)^2≤M+1 := by
    linarith only [ht,mul_nonneg (show 0≤M-n by linarith) (sub_nonneg.mpr ht1)]
  have q := step435 n t (a i) k nn tp xp ht
    ((mul_le_mul_of_nonneg_right kd (by positivity)).trans (hc t (a i) tp xp en))
  rw [es,er]
  linarith only [q,hpp]

theorem ex435 {n : ℕ} (hn : 2≤n) (a : Fin n → ℝ) (ha : ∀ i,0<a i)
    (h : ∑ i,(a i)^2=(n:ℝ)) :
    let k := √(1+3/(((n:ℝ)-1)^(1/3:ℝ)))+2*√((n:ℝ)-1)/n
    (n:ℝ)*(k+1) ≤ (∑ i,1/a i)+k*(∑ i,a i) := by
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  let M := (n:ℝ)-1
  let r := M^(1/3:ℝ)
  have hm : 1≤M := by dsimp [M]; linarith
  have hr : 1≤r := Real.one_le_rpow hm (by norm_num)
  have r3 : r^3=M := by
    dsimp [r]
    rw [show (1/3:ℝ)=((3:ℕ):ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  let d := √(1+3/r)+2*√M/(M+1)
  have d0 : 0≤d := by dsimp [d]; positivity
  have q := aux435 M d (fun t x => coeff435 M r t x hm hr r3) univ a (fun i _ => ha i)
    (by simpa using h) (by simp [M]) d d0 le_rfl
  simp only [card_univ,Fintype.card_fin,d,r,M,sub_add_cancel] at q
  dsimp
  linarith

private lemma coeff435alt (M a b p t x : ℝ) (hM : 1≤M) (ha : 0≤a) (_hp : 0≤p)
    (ha3 : a^3≤M) (hb : (M+1)*b^2≤(a+1)^3) (hp2 : p^2*(M+1)^2≤4*M)
    (ht : 0<t) (hx : 0<x) (e : M*t^2+x^2≤M+1) :
    (b+p)*(t*x)≤1+t+x := by
  have mp : 0<M := by linarith
  have h1 : p*(t*x)≤1 := by
    have z := sq_nonneg (√M*t-x)
    rw [sub_sq,mul_pow,Real.sq_sqrt mp.le] at z
    have z1 : (p*(M+1))^2≤(2*√M)^2 := by rw [mul_pow,mul_pow,Real.sq_sqrt mp.le];linarith
    have z2 : p*(M+1)≤2*√M := by nlinarith [Real.sqrt_nonneg M]
    apply le_of_mul_le_mul_left _ (show 0<M+1 by positivity)
    linarith only [z,e,mul_le_mul_of_nonneg_right z2 (show 0≤t*x by positivity)]
  have h3 : (a+1)^3*(t*x)^2 ≤ (a^3*t^2+x^2)*(t+x)^2 := by
    linarith only [mul_nonneg (sq_nonneg (a*t-x))
      (show 0≤x^2+2*(a+1)*t*x+a*t^2 by positivity)]
  have h4 : (b*(t*x))^2≤(t+x)^2 := by
    rw [mul_pow]
    apply le_of_mul_le_mul_left _ (show 0<M+1 by positivity)
    have e' : a^3*t^2+x^2≤M+1 := by linarith only [e,mul_le_mul_of_nonneg_right ha3 (sq_nonneg t)]
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (t*x)),h3,
      mul_le_mul_of_nonneg_right e' (sq_nonneg (t+x))]
  have h5 : b*(t*x)≤t+x := by nlinarith only [h4,ht,hx]
  linarith only [h1,h5]

theorem ex435note4 (a : Fin 4 → ℝ) (ha : ∀ i,0<a i) (h : ∑ i,(a i)^2=4) :
    8+4*√30 ≤ 2*(∑ i,1/a i)+√30*(∑ i,a i) := by
  have q := aux435 3 (1.9+0.86)
    (fun t x => coeff435alt 3 1.44 1.9 0.86 t x (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    univ a (fun i _ => ha i) (by simpa using h) (by norm_num) (√30/2) (by positivity)
    (by nlinarith [Real.sq_sqrt (show (0:ℝ)≤30 by norm_num)])
  norm_num at q
  simp only [one_div]
  linarith

theorem ex435note20 {n : ℕ} (hn : n≤20) (a : Fin n → ℝ) (ha : ∀ i,0<a i)
    (h : ∑ i,(a i)^2=(n:ℝ)) :
    3*(n:ℝ) ≤ (∑ i,1/a i)+2*(∑ i,a i) := by
  have q := aux435 19 (1.57+0.43)
    (fun t x => coeff435alt 19 2.668 1.57 0.43 t x (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    univ a (fun i _ => ha i) (by simpa using h)
    (by simp only [card_univ,Fintype.card_fin];linarith [show (n:ℝ)≤20 by exact_mod_cast hn])
    2 (by norm_num) (by norm_num)
  simp only [card_univ,Fintype.card_fin] at q
  linarith

end V34

#print axioms V34.ex435
#print axioms V34.ex435note4
#print axioms V34.ex435note20
