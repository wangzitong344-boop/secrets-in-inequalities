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
private theorem bern (u : ℝ) (hu : -1≤u) (n : ℕ) :
    1+(n:ℝ)*u ≤ (1+u)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith only [mul_le_mul_of_nonneg_right ih (show 0≤1+u by linarith),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg u)]

theorem prac411counter : (0:ℝ)+1+2=3 ∧
    (0:ℝ)^3+1^3+2^3+(3+1)^2*(3+5)/(1+0^2+1^2+2^2) < 3^2+7*3+5 := by norm_num

theorem prac411 {n : ℕ} (_hn : 3≤n) (x : Fin n → ℝ) (hx : ∀ i,0≤x i) (h : ∑ i,x i=(n:ℝ)) :
    (n:ℝ)^2+7*n+5 ≤ (∑ i,(x i)^(n+6))+(n+1:ℝ)^2*(n+5)/(1+∑ i,(x i)^2) := by
  have q := Finset.sum_le_sum (s:=univ) (fun i _ =>
    show x i+((n:ℝ)+5)*((x i)^2-x i) ≤ (x i)^(n+6) by
      have z := bern (x i-1) (by linarith [hx i]) (n+5)
      rw [add_sub_cancel,Nat.cast_add,Nat.cast_ofNat] at z
      rw [pow_succ (x i) (n+5)]
      linarith only [mul_le_mul_of_nonneg_right z (hx i)])
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,h] at q
  let S := ∑ i,(x i)^2
  have sp : 0≤S := sum_nonneg (fun i _ => sq_nonneg _)
  have u : (n:ℝ)^2+7*n+5 - (n+(n+5)*(S-n)) ≤ (n+1:ℝ)^2*(n+5)/(1+S) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg (show (0:ℝ)≤n+5 by positivity) (sq_nonneg (S-n))]
  dsimp [S] at u
  linarith

private noncomputable def c437 (n : ℕ) : ℝ :=
  if n=1 then 2 else 2*√((n:ℝ)-1)

private lemma mp437 (n : ℕ) (hn : 1≤n) :
    0≤c437 n ∧ 2*√(n:ℝ)*(n:ℝ)≤c437 n*((n:ℝ)+1) := by
  by_cases h1 : n=1
  · norm_num [h1,c437]
  have h2 : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
  rw [c437,if_neg h1]
  constructor
  · positivity
  · have z : (2*√(n:ℝ)*(n:ℝ))^2 ≤ (2*√((n:ℝ)-1)*((n:ℝ)+1))^2 := by
      simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (show (0:ℝ)≤n-1 by linarith)]
      nlinarith
    nlinarith only [z,show (0:ℝ)≤2*√((n:ℝ)-1)*((n:ℝ)+1) by positivity]

private lemma scale437 (n U V t x p k : ℝ)
    (hn : 0<n) (ht : 0<t) (ht1 : t≤1) (hp : 0≤p) (hk : 0≤k)
    (hv : 0≤V) (hm : t^2*(V+n)≤n*x^2)
    (hc : k*n≤p*(n+1)) (ih : p*V≤U*(V+n)) :
    k*(t^2*V)≤U/t*(t^2*(V+n)+x^2) := by
  have vp : 0<V+n := by positivity
  have sp : 0<t^2*(V+n)+x^2 := by positivity
  have h1 : k*t^2*(V+n) ≤ p*(t^2*(V+n)+x^2) := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [mul_le_mul_of_nonneg_right hc (show 0≤t^2*(V+n) by positivity),
      mul_le_mul_of_nonneg_left hm hp]
  have h2 : k*t^2*(V+n)*t ≤ p*(t^2*(V+n)+x^2) := by
    exact le_trans (mul_le_of_le_one_right (by positivity) ht1) h1
  rw [div_mul_eq_mul_div,le_div_iff₀ ht]
  apply le_of_mul_le_mul_right _ vp
  linarith only [mul_le_mul_of_nonneg_right h2 hv,mul_le_mul_of_nonneg_right ih sp.le]

private theorem aux437 {ι : Type} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s,0<a i) (h : ∑ i ∈ s,a i=s.card) :
    c437 s.card*((∑ i ∈ s,(a i)^2)-s.card) ≤
    ((∑ i ∈ s,1/a i)-s.card)*(∑ i ∈ s,(a i)^2) := by
  classical
  induction s using Finset.strongInductionOn generalizing a
  rename_i s ih
  rcases s.eq_empty_or_nonempty with e|e
  · simp [e]
  obtain ⟨i,hi,hm⟩ := s.exists_max_image a e
  let S := s.erase i
  let n := S.card
  have hn : s.card=n+1 := (Finset.card_erase_add_one hi).symm
  rw [← Finset.sum_erase_add _ (fun j => (a j)^2) hi, ← Finset.sum_erase_add _ (fun j => 1/a j) hi,
    hn,Nat.cast_succ]
  rw [← Finset.sum_erase_add _ _ hi,hn,Nat.cast_succ] at h
  change (∑ j ∈ S,a j)+a i=(n:ℝ)+1 at h
  by_cases h0 : n=0
  · have hS : S=∅ := Finset.card_eq_zero.mp h0
    simp [hS,h0] at h
    simp [show s.erase i=∅ from hS,h0,h]
  have np : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have nn : 1≤n := Nat.pos_of_ne_zero h0
  let t := (∑ j ∈ S,a j)/(n:ℝ)
  have hs (j) (hj : j∈S) : 0<a j := ha _ (Finset.mem_of_mem_erase hj)
  have tp : 0<t := div_pos (sum_pos hs (Finset.card_pos.mp nn)) np
  have ht : (n:ℝ)*t+a i=n+1 := by dsimp [t];rw [mul_div_cancel₀ _ np.ne']; exact h
  have xp := ha i hi
  have ht1 : t≤1 := by
    have q := sum_le_sum (s:=S) (fun j hj => hm j (Finset.mem_of_mem_erase hj))
    rw [sum_const,nsmul_eq_mul] at q
    change ∑ j ∈ S,a j ≤ (n:ℝ)*a i at q
    have tx : t≤a i := by dsimp [t];rw [div_le_iff₀ np,mul_comm];exact q
    nlinarith
  let b := fun j => a j/t
  have b0 (j) (hj : j∈S) : 0<b j := div_pos (hs j hj) tp
  have b1 : ∑ j ∈ S,b j = (n:ℝ) := by
    dsimp [b]
    rw [← Finset.sum_div,div_eq_iff tp.ne']
    linarith
  have hp := ih S (Finset.erase_ssubset hi) b b0 b1
  let V := (∑ j ∈ S,(b j)^2)-(n:ℝ)
  let U := (∑ j ∈ S,1/b j)-(n:ℝ)
  have hv : 0≤V := by
    have q := Finset.sum_nonneg (s:=S) (fun j _ => sq_nonneg (b j-1))
    simp only [sub_sq,mul_one,sum_add_distrib,sum_sub_distrib,← mul_sum,b1,sum_const,nsmul_eq_mul,
      show S.card=n from rfl] at q
    dsimp [V];linarith

  have id (j) : a j=t*b j := by dsimp [b];field_simp
  have es : (∑ j ∈ s.erase i,(a j)^2) = t^2*(V+n) := by
    dsimp [V]
    rw [sub_add_cancel,Finset.mul_sum]
    exact sum_congr rfl (fun j _ => by rw [id j,mul_pow])
  have er : (∑ j ∈ s.erase i,1/a j) = (U+n)/t := by
    dsimp [U]
    rw [sub_add_cancel,Finset.sum_div]
    exact sum_congr rfl (fun j _ => by rw [id j,div_div,mul_comm])
  have vm : t^2*(V+n)≤n*(a i)^2 := by
    rw [← es]
    have q := sum_le_sum (s:=S) (fun j hj => pow_le_pow_left₀ (hs j hj).le
      (hm j (Finset.mem_of_mem_erase hj)) 2)
    rw [sum_const,nsmul_eq_mul] at q
    exact q
  have hp' : c437 n*V≤U*(V+n) := by dsimp [U,V];rw [sub_add_cancel];exact hp
  have q := scale437 n U V t (a i) (c437 n) (2*√(n:ℝ)) np tp ht1 (mp437 n nn).1
    (by positivity) hv vm (mp437 n nn).2 hp'
  let B := (n:ℝ)*(n+1)*(t-1)^2
  have z : a i=(n:ℝ)+1-n*t := by linarith
  have v : t^2*(V+n)+(a i)^2-(n+1)=t^2*V+B := by dsimp [B]; rw [z]; ring
  have u : (U+n)/t+1/a i-(n+1)=U/t+B/(t*a i) := by
    dsimp [B]; field_simp; rw [z];ring
  have am : 2*√(n:ℝ)*(t*a i)≤t^2*(V+n)+(a i)^2 := by
    have w := sq_nonneg (√(n:ℝ)*t-a i)
    rw [sub_sq,mul_pow,Real.sq_sqrt np.le] at w
    linarith only [w,mul_nonneg (sq_nonneg t) hv]
  have r : 2*√(n:ℝ)*B ≤ B/(t*a i)*(t^2*(V+n)+(a i)^2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right am (show 0≤B by dsimp [B]; positivity)]
  have hc : c437 (n+1)=2*√(n:ℝ) := by
    unfold c437
    rw [if_neg (by omega),Nat.cast_succ,add_sub_cancel_right]
  rw [es,er,v,u,hc]
  linarith only [q,r]

theorem ex437 {n : ℕ} (hn : 1≤n) (a : Fin n → ℝ) (ha : ∀ i,0<a i) (h : ∑ i,a i=(n:ℝ)) :
    n+2*√((n:ℝ)-1) ≤ (∑ i,1/a i)+2*n*√((n:ℝ)-1)/(∑ i,(a i)^2) := by
  have hne : (univ : Finset (Fin n)).Nonempty :=
    Finset.card_pos.mp (by simpa using hn)
  have sp : 0<∑ i,(a i)^2 := sum_pos (fun i _ => pow_pos (ha i) _) hne
  have q := aux437 univ a (fun i _ => ha i) (by simpa using h)
  simp only [card_univ,Fintype.card_fin] at q
  rw [← sub_le_iff_le_add',le_div_iff₀ sp]
  by_cases h1 : n=1
  · subst n
    simp at h ⊢
    simp [h]
  · rw [c437,if_neg h1] at q
    linarith

end V34

#print axioms V34.prac411counter
#print axioms V34.prac411
#print axioms V34.ex437
