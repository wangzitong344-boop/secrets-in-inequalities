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
private def cond432 (n k : ℝ) : Prop :=
  1≤k ∨ n^2*(1-k)^2≤4*k*(k+1)*(n-1)

private theorem down432 (n k u : ℝ) (hn : 2≤n) (hk : 0<k) (hu : k≤u)
    (hc : cond432 (n+1) k) : cond432 n u := by
  by_cases hu1 : 1≤u
  · exact Or.inl hu1
  right
  rcases hc with hc|hc
  · linarith
  rw [add_sub_cancel_right] at hc
  have c1 : n^2*n ≤ (n+1)^2*(n-1) := by nlinarith
  have c2 : (1-u)^2≤(1-k)^2 := by nlinarith
  have c3 : 4*k*(k+1)≤4*u*(u+1) := by nlinarith
  have np : 0<n := by linarith
  have np1 : 0<n-1 := by linarith
  apply le_of_mul_le_mul_right _ np
  linarith only [mul_le_mul_of_nonneg_right hc np1.le,
    mul_le_mul_of_nonneg_right c1 (sq_nonneg (1-k)),
    mul_le_mul_of_nonneg_left c2 (show 0≤n^2*n by positivity),
    mul_le_mul_of_nonneg_right c3 (show 0≤(n-1)*n by positivity)]

private theorem step432 (n k t x : ℝ) (hn : 1≤n) (hk : 0<k) (ht : 0≤t) (hx : 0≤x)
    (hc : cond432 (n+1) k) (e : n*t+x=n+1) :
    n*t/(k+t^2)+x/(k+x^2)≤(n+1)/(k+1) := by
  have np : 0<n := by linarith
  have z : x=n+1-n*t := by linarith
  have g : t*x-k*(t+x+1)≤0 := by
    rcases hc with hc|hc
    · have q := mul_le_mul_of_nonneg_right hc (show 0≤t+x+1 by positivity)
      apply le_trans (show t*x-k*(t+x+1) ≤ t*x-1*(t+x+1) by linarith)
      rw [z]
      linarith only [mul_nonneg np.le (sq_nonneg (t-1))]
    · rw [z]
      apply le_of_mul_le_mul_left _ np
      linarith only [hc,sq_nonneg (2*n*t-(k*(n-1)+(n+1)))]
  have q := mul_nonpos_of_nonneg_of_nonpos
    (show 0≤n*(n+1)*(1-t)^2 by positivity) g
  have id :
      n*t*(k+x^2)*(k+1)+x*(k+t^2)*(k+1)-(n+1)*(k+t^2)*(k+x^2)=
      n*(n+1)*(1-t)^2*(t*x-k*(t+x+1)) := by
    rw [z]
    ring
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [id,q]

private theorem aux432 {ι : Type} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s,0≤a i) (h : ∑ i ∈ s,a i=s.card)
    (k : ℝ) (hk : 0<k) (hc : cond432 s.card k) :
    (∑ i ∈ s,a i/(k+(a i)^2))≤(s.card:ℝ)/(k+1) := by
  classical
  induction s using Finset.strongInductionOn generalizing a k
  rename_i s ih
  rcases s.eq_empty_or_nonempty with e|e
  · simp [e]
  obtain ⟨i,hi,hm⟩ := s.exists_max_image a e
  let S := s.erase i
  let n := S.card
  have hn : s.card=n+1 := (Finset.card_erase_add_one hi).symm
  rw [← Finset.sum_erase_add _ _ hi,hn,Nat.cast_succ]
  rw [← Finset.sum_erase_add _ _ hi,hn,Nat.cast_succ] at h
  rw [hn,Nat.cast_succ] at hc
  change (∑ j ∈ S,a j)+a i=(n:ℝ)+1 at h
  by_cases h0 : n=0
  · have hS : S=∅ := Finset.card_eq_zero.mp h0
    simp [hS,h0] at h
    simp [show s.erase i=∅ from hS,h0,h]
  have np : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have nn : (1:ℝ)≤n := by exact_mod_cast (Nat.pos_of_ne_zero h0 : 1≤n)
  let t := (∑ j ∈ S,a j)/(n:ℝ)
  have hs (j) (hj : j∈S) : 0≤a j := ha _ (Finset.mem_of_mem_erase hj)
  have tp : 0≤t := div_nonneg (sum_nonneg hs) np.le
  have ht : (n:ℝ)*t+a i=n+1 := by dsimp [t];rw [mul_div_cancel₀ _ np.ne']; exact h
  have xp := ha i hi
  have ht1 : t≤1 := by
    have q := sum_le_sum (s:=S) (fun j hj => hm j (Finset.mem_of_mem_erase hj))
    rw [sum_const,nsmul_eq_mul] at q
    change ∑ j ∈ S,a j ≤ (n:ℝ)*a i at q
    have tx : t≤a i := by dsimp [t];rw [div_le_iff₀ np,mul_comm];exact q
    nlinarith
  apply le_trans _ (step432 n k t (a i) nn hk tp xp hc ht)
  rw [add_le_add_iff_right]
  change (∑ j ∈ S,a j/(k+(a j)^2))≤(n:ℝ)*t/(k+t^2)
  rcases tp.eq_or_lt with tz|tp
  · have z : ∑ j ∈ S,a j=0 := by rw [← tz,mul_zero] at ht; linarith
    have z' := (Finset.sum_eq_zero_iff_of_nonneg hs).mp z
    simp [← tz,Finset.sum_eq_zero (s:=S) (f:=fun j => a j/(k+(a j)^2))
      (fun j hj => by simp [z' j hj])]
  let b := fun j => a j/t
  have b0 (j) (hj : j∈S) : 0≤b j := div_nonneg (hs j hj) tp.le
  have b1 : ∑ j ∈ S,b j = (n:ℝ) := by
    dsimp [b]
    rw [← Finset.sum_div,div_eq_iff tp.ne']
    linarith
  let u := k/t^2
  have up : 0<u := by dsimp [u]; positivity
  have hp : (∑ j ∈ S,b j/(u+(b j)^2))≤(n:ℝ)/(u+1) := by
    by_cases h1 : n=1
    · obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show S.card=1 from h1)
      have z : b j=1 := by simpa [hj,h1] using b1
      simp [hj,h1,z]
    have ku : k≤u := by
      dsimp [u]; rw [le_div_iff₀ (by positivity)]
      exact mul_le_of_le_one_right hk.le (by nlinarith)
    have h2 : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
    exact ih S (Finset.erase_ssubset hi) b b0 b1 u up (down432 n k u h2 hk ku hc)
  have sh : ∑ j ∈ S,a j/(k+(a j)^2)=(∑ j ∈ S,b j/(u+(b j)^2))/t := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro j _
    dsimp [b,u]
    field_simp
    ring
  rw [sh]
  apply le_trans (div_le_div_of_nonneg_right hp tp.le)
  apply le_of_eq
  dsimp [u]
  field_simp
  ring

noncomputable def k432 (u : ℝ) : ℝ :=
  if u=2 then 1/3 else (u^2+2*u-2-2*√((u^2-1)*(2*u-1)))/(u-2)^2

private theorem k432_spec (u : ℝ) (hu : 2≤u) : 0<k432 u ∧ cond432 u (k432 u) := by
  rcases hu.eq_or_lt with h|h
  · subst u
    norm_num [k432,cond432]
  have up : 0<u := by linarith
  have um : 0<u-2 := by linarith
  let A := u^2+2*u-2
  let B := 2*√((u^2-1)*(2*u-1))
  have ap : 0<A := by dsimp [A];nlinarith
  have bp : 0≤B := by dsimp [B];positivity
  have q : A^2-B^2=u^2*(u-2)^2 := by
    dsimp [A,B]
    rw [mul_pow,Real.sq_sqrt (mul_nonneg (by nlinarith) (by linarith))]
    ring
  have b1 : B<A := by
    have e : 0<u^2*(u-2)^2 := by positivity
    nlinarith
  have k : k432 u=(A-B)/(u-2)^2 := by unfold k432;rw [if_neg (by linarith)]
  have e : (u-2)^2*(k432 u)^2-2*A*k432 u+u^2=0 := by
    have z : (u-2)^2*k432 u=A-B := by rw [k,mul_div_cancel₀ _ (by positivity)]
    apply mul_left_cancel₀ (show (u-2)^2≠0 by positivity)
    have r : ((u-2)^2*k432 u)^2-2*A*((u-2)^2*k432 u)+u^2*(u-2)^2=0 := by
      rw [z]
      linarith only [q]
    linarith only [r]
  constructor
  · rw [k]; exact div_pos (sub_pos.mpr b1) (by positivity)
  · right
    dsimp [A] at e
    linarith only [e]

theorem ex432 {n : ℕ} (hn : 2≤n) (a : Fin n → ℝ) (ha : ∀ i,0≤a i) (h : ∑ i,a i=(n:ℝ)) :
    (∑ i,a i/(k432 n+(a i)^2))≤(n:ℝ)/(k432 n+1) := by
  have q := k432_spec n (by exact_mod_cast hn)
  simpa using aux432 univ a (fun i _ => ha i) (by simpa using h) (k432 n)
    q.1 (by simpa using q.2)

end V34

#print axioms V34.ex432
