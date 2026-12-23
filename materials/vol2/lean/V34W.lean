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
private theorem step42 (n k t x : ℝ) (hn : 1≤n) (hk : 0<k) (ht : 0<t) (hx : 0≤x)
    (hc : k*n≤n+1) (e : n*t+x=n+1) :
    (n+1)/(k+1)≤n/(k+t^2)+1/(k+x^2) := by
  have np : 0<n := by linarith
  have g : 0≤t+x+t*x-k := by
    have s : k≤t+x := by apply le_of_mul_le_mul_right _ np; nlinarith
    linarith [mul_nonneg ht.le hx]
  have z : x=n+1-n*t := by linarith
  have q := mul_nonneg (show 0≤n*(n+1)*(1-t)^2 by positivity) g
  have id :
      n*(k+x^2)*(k+1)+(k+t^2)*(k+1)-(n+1)*(k+t^2)*(k+x^2)=
      n*(n+1)*(1-t)^2*(t+x+t*x-k) := by rw [z];ring
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [id,q]

private theorem aux42 {ι : Type} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s,0≤a i) (h : ∑ i ∈ s,a i=s.card)
    (k : ℝ) (hk : 0<k) (hc : k*((s.card:ℝ)-1)≤s.card) :
    (s.card:ℝ)/(k+1)≤(∑ i ∈ s,1/(k+(a i)^2)) := by
  classical
  induction s using Finset.strongInductionOn generalizing a k
  rename_i s ih
  rcases s.eq_empty_or_nonempty with e|e
  · simp [e]
  obtain ⟨i,hi,hm⟩ := s.exists_min_image a e
  let S := s.erase i
  let n := S.card
  have hn : s.card=n+1 := (Finset.card_erase_add_one hi).symm
  rw [← Finset.sum_erase_add _ _ hi,hn,Nat.cast_succ]
  rw [← Finset.sum_erase_add _ _ hi,hn,Nat.cast_succ] at h
  rw [hn,Nat.cast_succ,add_sub_cancel_right] at hc
  change (∑ j ∈ S,a j)+a i=(n:ℝ)+1 at h
  by_cases h0 : n=0
  · have hS : S=∅ := Finset.card_eq_zero.mp h0
    simp [hS,h0] at h
    simp [show s.erase i=∅ from hS,h0,h]
  have np : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have nn : (1:ℝ)≤n := by exact_mod_cast (Nat.pos_of_ne_zero h0 : 1≤n)
  let t := (∑ j ∈ S,a j)/(n:ℝ)
  have hs (j) (hj : j∈S) : 0≤a j := ha _ (Finset.mem_of_mem_erase hj)
  have ht : (n:ℝ)*t+a i=n+1 := by dsimp [t];rw [mul_div_cancel₀ _ np.ne']; exact h
  have xp := ha i hi
  have ht1 : 1≤t := by
    have q := sum_le_sum (s:=S) (fun j hj => hm j (Finset.mem_of_mem_erase hj))
    rw [sum_const,nsmul_eq_mul] at q
    change (n:ℝ)*a i ≤ ∑ j ∈ S,a j at q
    have tx : a i≤t := by dsimp [t];rw [le_div_iff₀ np,mul_comm];exact q
    nlinarith
  have tp : 0<t := by linarith
  apply le_trans (step42 n k t (a i) nn hk tp xp hc ht)
  rw [add_le_add_iff_right]
  change (n:ℝ)/(k+t^2)≤(∑ j ∈ S,1/(k+(a j)^2))
  let b := fun j => a j/t
  have b0 (j) (hj : j∈S) : 0≤b j := div_nonneg (hs j hj) tp.le
  have b1 : ∑ j ∈ S,b j = (n:ℝ) := by
    dsimp [b]
    rw [← Finset.sum_div,div_eq_iff tp.ne']
    linarith
  let u := k/t^2
  have up : 0<u := by dsimp [u]; positivity
  have hp : (n:ℝ)/(u+1)≤(∑ j ∈ S,1/(u+(b j)^2)) := by
    have ku : u≤k := by
      dsimp [u]; rw [div_le_iff₀ (by positivity)]
      exact le_mul_of_one_le_right hk.le (by nlinarith)
    have h2 : u*((n:ℝ)-1)≤n := by
      have kl : k*((n:ℝ)-1)≤n := by
        apply le_of_mul_le_mul_right _ np
        linarith only [mul_le_mul_of_nonneg_right hc (show 0≤(n:ℝ)-1 by linarith)]
      exact le_trans (mul_le_mul_of_nonneg_right ku (sub_nonneg.mpr nn)) kl
    exact ih S (Finset.erase_ssubset hi) b b0 b1 u up h2
  have sh : ∑ j ∈ S,1/(k+(a j)^2)=(∑ j ∈ S,1/(u+(b j)^2))/t^2 := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro j _
    dsimp [b,u]
    field_simp
  rw [sh]
  apply le_trans _ (div_le_div_of_nonneg_right hp (sq_nonneg t))
  apply le_of_eq
  dsimp [u]
  field_simp
  ring

theorem prac42 {n : ℕ} (hn : 1≤n) (a : Fin n → ℝ) (ha : ∀ i,0≤a i) (h : ∑ i,a i=(n:ℝ)) :
    (n:ℝ)/(2*n-1) ≤ ∑ i,1/((n:ℝ)+(n-1)*(a i)^2) := by
  by_cases h1 : n=1
  · subst n
    norm_num
  have h2 : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
  have np : (0:ℝ)<n := by linarith
  have nm : (0:ℝ)<n-1 := by linarith
  have np' : (0:ℝ)<2*n-1 := by linarith
  let k := (n:ℝ)/(n-1)
  have kp : 0<k := div_pos np nm
  have q := aux42 univ a (fun i _ => ha i) (by simpa using h) k kp
    (by simp only [card_univ,Fintype.card_fin,k,div_mul_cancel₀ _ nm.ne'];exact le_rfl)
  simp only [card_univ,Fintype.card_fin] at q
  have r := div_le_div_of_nonneg_right q nm.le
  rw [Finset.sum_div] at r
  have u : (n:ℝ)/(2*n-1)=(n:ℝ)/(k+1)/(n-1) := by
    rw [div_div,add_mul,show k*((n:ℝ)-1)=n from div_mul_cancel₀ _ nm.ne']
    ring
  rw [u]
  apply le_trans r
  exact Finset.sum_le_sum (fun i _ => by
    rw [div_div,add_mul,show k*((n:ℝ)-1)=n from div_mul_cancel₀ _ nm.ne',mul_comm ((a i)^2)])

theorem ex332sharp (ε : ℝ) (he : 0<ε) : ∃ x y z : ℝ,
    0<x ∧ 0<y ∧ 0<z ∧ x<y+z ∧ y<z+x ∧ z<x+y ∧ 1/x+1/y+1/z=3 ∧
    √(x+y-z)+√(y+z-x)+√(z+x-y)<2*√(5/3)+ε := by
  let p := √(5/3:ℝ)
  have hp : 0<p := by dsimp [p]; positivity
  let t := ε/(2*p)
  have tp : 0<t := by dsimp [t]; positivity
  let z := (1+4/(1+t^2))/3
  have zp : 0<z := by dsimp [z]; positivity
  let x := z*(1+t^2)/2
  have xp : 0<x := by dsimp [x]; positivity
  have e : x+x-z=t^2*z := by dsimp [x];ring
  have q : 1/x+1/x+1/z=3 := by
    have u : z*(1+t^2)=(5+t^2)/3 := by dsimp [z];field_simp;ring
    dsimp [x]
    field_simp
    linarith only [congrArg (fun r : ℝ => r*z) u]
  refine ⟨x,x,z,xp,xp,zp,by linarith,by linarith,by linarith [show 0<t^2*z by positivity],q,?_⟩
  rw [e,add_sub_cancel_left,add_sub_cancel_right,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq tp.le]
  have l : √z≤p := by
    apply Real.sqrt_le_sqrt
    dsimp [z]
    have z1 : 4/(1+t^2)≤4 := by rw [div_le_iff₀ (by positivity)];nlinarith
    linarith
  have h1 : t*p=ε/2 := by dsimp [t];field_simp;ring
  change _ < 2*p+ε
  linarith [mul_le_mul_of_nonneg_left l tp.le]

private theorem two3310 (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (e : x^2+y^2=1) :
    (1-x)*(1-y) ≤ (1-1/√2)^2 := by
  have r : (√2)^2=2 := Real.sq_sqrt (by norm_num)
  have r0 : 0<(√2:ℝ) := by positivity
  have h : 1/√2=√2/2 := by field_simp
  have s : x+y≤√2 := by nlinarith [sq_nonneg (x-y)]
  have t : 1≤x+y := by nlinarith [mul_nonneg hx hy]
  rw [h]
  linarith only [r,e,mul_nonneg (sub_nonneg.mpr s) (show 0≤√2+(x+y)-2 by linarith)]

private theorem small3310 (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (e : 3*(x^2+y^2)≤2) :
    (1-x)*(1-y) ≤ 1-√(x^2+y^2) := by
  have sx : x+y≤7/6 := by nlinarith [sq_nonneg (x-y)]
  have c : 0≤2-2*x-2*y+x*y := by
    linarith only [e,mul_nonneg (sub_nonneg.mpr sx)
      (show 0≤4-7/6-(x+y) by linarith)]
  have u : 0≤x+y-x*y := by nlinarith [sq_nonneg (x-y),mul_le_mul_of_nonneg_left sx (add_nonneg hx hy)]
  have q : x^2+y^2≤(x+y-x*y)^2 := by
    linarith only [mul_nonneg (mul_nonneg hx hy) c]
  linarith only [Real.sqrt_le_iff.mpr ⟨u,q⟩]

private theorem aux3310 {ι : Type} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s,0≤a i) (h : ∑ i ∈ s,(a i)^2=1) :
    (∏ i ∈ s, (1-a i)) ≤ (1-1/√2)^2 := by
  classical
  induction s using Finset.strongInductionOn generalizing a
  rename_i s ih
  rcases s.eq_empty_or_nonempty with e|e
  · simp [e] at h
  obtain ⟨i,hi,hm⟩ := s.exists_min_image a e
  let S := s.erase i
  have hs (j) (hj : j∈S) : 0≤a j := ha _ (Finset.mem_of_mem_erase hj)
  rw [← Finset.sum_erase_add _ _ hi] at h
  rw [← Finset.prod_erase_mul _ _ hi]
  change (∑ j ∈ S,(a j)^2)+(a i)^2=1 at h
  change (∏ j ∈ S,(1-a j))*(1-a i)≤_
  have x0 := ha i hi
  rcases S.eq_empty_or_nonempty with se|se
  · rw [se,sum_empty,zero_add] at h
    rw [show a i=1 by nlinarith,sub_self,mul_zero]
    exact sq_nonneg _
  obtain ⟨j,hj,hjmin⟩ := S.exists_min_image a se
  let T := S.erase j
  have y0 := hs j hj
  have xy := hm j (Finset.mem_of_mem_erase hj)
  rw [← Finset.sum_erase_add _ _ hj] at h
  rw [← Finset.prod_erase_mul _ _ hj]
  change (∑ k ∈ T,(a k)^2)+(a j)^2+(a i)^2=1 at h
  rcases T.eq_empty_or_nonempty with te|te
  · rw [te,sum_empty,zero_add] at h
    rw [show S.erase j=∅ from te,prod_empty,one_mul]
    exact two3310 _ _ y0 x0 h
  have lo (k) (hk : k∈T) := hs k (Finset.mem_of_mem_erase hk)
  have hi1 (k) (hk : k∈T) : (a k)^2 ≤ ∑ k ∈ T,(a k)^2 :=
    single_le_sum (f:=fun k => (a k)^2) (fun _ _ => sq_nonneg _) hk
  obtain ⟨k,hk⟩ := te
  have yz := hjmin k (Finset.mem_of_mem_erase hk)
  have sm : 3*((a j)^2+(a i)^2)≤2 := by nlinarith [hi1 k hk]
  have pr : 0≤∏ k ∈ T,(1-a k) := by
    apply prod_nonneg
    intro l hl
    nlinarith [hi1 l hl,sq_nonneg (a j),sq_nonneg (a i)]
  let r := √((a j)^2+(a i)^2)
  let b := fun l => if l=j then r else a l
  have bj : b j=r := by simp [b]
  have bt (l) (hl : l∈T) : b l=a l := if_neg (Finset.mem_erase.mp hl).1
  have bp (l) (hl : l∈S) : 0≤b l := by
    by_cases e : l=j
    · rw [e,bj];dsimp [r];positivity
    · rw [bt l (Finset.mem_erase.mpr ⟨e,hl⟩)];exact hs l hl
  have bs : ∑ l ∈ S,(b l)^2=1 := by
    rw [← Finset.sum_erase_add _ _ hj,bj,Finset.sum_congr (show S.erase j=T from rfl)
      (g:=fun l => (a l)^2) (fun l hl => by rw [bt l hl])]
    dsimp [r]; rw [Real.sq_sqrt (by positivity)]; linarith
  have q := ih S (Finset.erase_ssubset hi) b bp bs
  rw [← Finset.prod_erase_mul _ _ hj,bj,Finset.prod_congr (show S.erase j=T from rfl)
    (g:=fun l => 1-a l) (fun l hl => by rw [bt l hl])] at q
  rw [mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left (small3310 _ _ y0 x0 sm) pr) q

theorem ex3310bound {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i,0≤x i) (h : ∑ i,(x i)^2=1) :
    (∏ i,(1-x i))≤(1-1/√2)^2 := aux3310 univ x (fun i _ => hx i) h

theorem ex3310attain {n : ℕ} (hn : 2≤n) :
    ∃ x : Fin n → ℝ, (∀ i,0≤x i) ∧ ∑ i,(x i)^2=1 ∧ (∏ i,(1-x i))=(1-1/√2)^2 := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
  rw [hm,Nat.add_comm]
  let p := 1/(√2:ℝ)
  let x : Fin (m+2) → ℝ := Fin.cons p (Fin.cons p (fun _ : Fin m => (0:ℝ)))
  have z : p^2=1/2 := by dsimp [p];rw [div_pow,Real.sq_sqrt (by norm_num)];norm_num
  refine ⟨x,?_,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [x,p]
    · refine Fin.cases ?_ (fun k => ?_) j
      · simp [x,p]
      · simp [x]
  · simp [x,Fin.sum_univ_succ,z]
    <;> norm_num
  · simp [x,Fin.prod_univ_succ,p,pow_two]

theorem ex3310one (x : ℝ) (hx : 0≤x) (h : x^2=1) : 1-x=0 := by nlinarith

end V34

#print axioms V34.prac42
#print axioms V34.ex332sharp
#print axioms V34.ex3310bound
#print axioms V34.ex3310attain
#print axioms V34.ex3310one
