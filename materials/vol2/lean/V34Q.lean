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
private theorem giSum {ι : Type} (D : ℝ → Prop) (F G d : ℝ → ℝ) (H : ℝ → ℝ → Prop)
    (pos : ∀ x, D x → 0≤x)
    (closed : ∀ x t, D x → 0<t → D (x/t))
    (pick : ∀ (s : Finset ι) (a : ι → ℝ), s.Nonempty → (∀ i ∈ s,D (a i)) →
      ∑ i ∈ s,a i=s.card → ∃ i ∈ s, H (a i) 1)
    (rem : ∀ (n t x : ℝ), 1≤n → D x → H x 1 → (0<t ∨ D 0) → n*t+x=n+1 → 0<t)
    
    (fh : ∀ x t, D x → 0<t → F (t*x)=F t*F x)
    (gh : ∀ x t, D x → 0<t → G (t*x)=G t*G x)
    (f1 : F 1=1) (g1 : G 1=1)
    (pat : ∀ x, 0<x → 0≤F x)
    (scale : ∀ (n : ℕ) (t x : ℝ), 2≤n → D x → H x 1 → 0<t → (n:ℝ)*t+x=n+1 →
      d (n+1)*G t ≤ F t*d n)
    (step : ∀ (n : ℕ) (t x : ℝ), 1≤n → D x → H x 1 → 0<t → (n:ℝ)*t+x=n+1 →
      d (n+1)*(n*G t+G x-(n+1)) ≤ n*F t+F x-(n+1))
    (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s,D (a i)) (h : ∑ i ∈ s,a i=s.card)
    (Glo : ∀ (s : Finset ι) (b : ι → ℝ), (∀ i ∈ s,D (b i)) → ∑ i ∈ s,b i=s.card →
      (s.card:ℝ) ≤ ∑ i ∈ s,G (b i)) :
    d s.card*((∑ i ∈ s,G (a i))-s.card) ≤ (∑ i ∈ s,F (a i))-s.card := by
  classical
  induction s using Finset.strongInductionOn generalizing a
  rename_i s ih
  rcases s.eq_empty_or_nonempty with e|e
  · simp [e]
  obtain ⟨i,hi,hm⟩ := pick s a e ha h
  let S := s.erase i
  let n := S.card
  have hn : (s.card:ℝ)=(n:ℝ)+1 := by
    have z := Finset.card_erase_add_one hi
    exact_mod_cast z.symm
  rw [← Finset.sum_erase_add _ (fun j => G (a j)) hi, ← Finset.sum_erase_add _ (fun j => F (a j)) hi,hn]
  rw [← Finset.sum_erase_add _ _ hi,hn] at h
  change (∑ j ∈ S,a j)+a i=(n:ℝ)+1 at h
  by_cases h0 : n=0
  · have hS : S=∅ := Finset.card_eq_zero.mp h0
    simp [hS,h0] at h
    simp [show s.erase i=∅ from hS,h0,h,f1,g1]
  have np : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have nn : 1≤n := Nat.pos_of_ne_zero h0
  let t := (∑ j ∈ S,a j)/(n:ℝ)
  have tl : 0≤t := div_nonneg (sum_nonneg (fun j hj => pos _ (ha j (Finset.mem_of_mem_erase hj)))) np.le
  have ht : (n:ℝ)*t+a i=n+1 := by dsimp [t];rw [mul_div_cancel₀ _ np.ne']; exact h
  have tp : 0<t := by
    apply rem n t (a i) (by exact_mod_cast nn) (ha i hi) hm _ ht
    rcases tl.eq_or_lt with he|he
    · right
      obtain ⟨j,hj⟩ := Finset.card_pos.mp nn
      have z : ∑ j ∈ S,a j=0 := by rw [← mul_div_cancel₀ (∑ j ∈ S,a j) np.ne'];change (n:ℝ)*t=0;rw [← he,mul_zero]
      have zj := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k hk => pos _ (ha k (Finset.mem_of_mem_erase hk)))).mp z j hj
      rw [← zj]
      exact ha _ (Finset.mem_of_mem_erase hj)
    · exact Or.inl he
  let b := fun j => a j/t
  have b0 (j) (hj : j∈S) : D (b j) := closed _ _ (ha j (Finset.mem_of_mem_erase hj)) tp
  have b1 : ∑ j ∈ S,b j = (n:ℝ) := by
    dsimp [b]
    rw [← Finset.sum_div,div_eq_iff tp.ne']
    linarith
  have hp := ih S (Finset.erase_ssubset hi) b b0 b1
  have vp := Glo S b b0 b1
  let V := (∑ j ∈ S,G (b j))-(n:ℝ)
  let U := (∑ j ∈ S,F (b j))-(n:ℝ)
  change d n*V ≤ U at hp
  have ge : 0≤V := sub_nonneg.mpr vp
  have id (j) : a j=t*b j := by dsimp [b];field_simp
  have prod (L : ℝ → ℝ) (lc : ∀ x t,D x → 0<t → L (t*x)=L t*L x) :
      ∑ j ∈ s.erase i,L (a j)=L t*∑ j ∈ S,L (b j) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun j hj => by rw [id j, lc _ _ (b0 j hj) tp])
  rw [prod F fh,prod G gh]
  have q : d (n+1)*G t*V ≤ F t*d n*V := by
    by_cases hn1 : n=1
    · obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show S.card=1 from hn1)
      have z : b j=1 := by simpa [hj,hn1] using b1
      have vz : V=0 := by simp [V,hj,hn1,z,g1]
      rw [vz,mul_zero,mul_zero]
    · exact mul_le_mul_of_nonneg_right (scale n t _ (by omega) (ha i hi) hm tp ht) ge
  have r := mul_le_mul_of_nonneg_left hp (pat t tp)
  have m := step n t _ nn (ha i hi) hm tp ht
  dsimp [U,V] at q r
  linarith only [q,r,m]

private lemma squares_lo {ι : Type} (s : Finset ι) (b : ι → ℝ)
    (h : ∑ i ∈ s,b i=s.card) : (s.card:ℝ) ≤ ∑ i ∈ s,(b i)^2 := by
  have q := Finset.sum_nonneg (s:=s) (fun j _ => sq_nonneg (b j-1))
  simp only [sub_sq,mul_one,sum_add_distrib,sum_sub_distrib,← mul_sum,h,sum_const,nsmul_eq_mul] at q
  linarith

private theorem gimin {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i,0≤a i) (h : ∑ i,a i=(n:ℝ))
    (G d : ℝ → ℝ) (W : ℝ → ℝ → ℝ) (gh : ∀ x t, G (t*x)=G t*G x) (g1 : G 1=1)
    (gt : ∀ x,1≤x → 0≤G x ∧ G x≤x^4)
    (gv : ∀ (m t x : ℝ), m*t+x=m+1 → m*G t+G x-(m+1)=m*(m+1)*(t-1)^2*
      (W t x))
    (Glo : ∀ (s : Finset (Fin n)) (b : Fin n → ℝ), (∀ i ∈ s,0≤b i) → ∑ i ∈ s,b i=s.card →
      (s.card:ℝ) ≤ ∑ i ∈ s,G (b i))
    (dm : ∀ m : ℕ,2≤m → 0≤d (m+1) ∧ d (m+1)≤d m)
    (st : ∀ (m : ℕ) (t x : ℝ),1≤m → 0≤x → (m:ℝ)*t+x=m+1 →
      d (m+1)*(W t x) ≤ t^2+t*x+x^2+t+x+1) :
    d n*((∑ i,G (a i))-n) ≤ (∑ i,(a i)^4)-n := by
  have pick (s : Finset (Fin n)) (b : Fin n → ℝ) (hs : s.Nonempty) (_ : ∀ i ∈ s,0≤b i)
      (hb : ∑ i ∈ s,b i=s.card) : ∃ i ∈ s, b i≤1 := by
    obtain ⟨i,hi,hm⟩ := s.exists_min_image b hs
    refine ⟨i,hi,?_⟩
    have q := sum_le_sum hm
    rw [hb,sum_const,nsmul_eq_mul] at q
    have hp : (0:ℝ)<s.card := by exact_mod_cast hs.card_pos
    nlinarith
  have sc (m : ℕ) (t x : ℝ) (hm : 2≤m) (_ : 0≤x) (hx : x≤1) (_ : 0<t)
      (e : (m:ℝ)*t+x=m+1) : d (m+1)*G t ≤ t^4*d m := by
    have h2 : (2:ℝ)≤m := by exact_mod_cast hm
    have ht1 : 1≤t := by nlinarith
    rw [mul_comm (t^4)]
    exact mul_le_mul (dm m hm).2 (gt t ht1).2 (gt t ht1).1 ((dm m hm).1.trans (dm m hm).2)
  have step (m : ℕ) (t x : ℝ) (hm : 1≤m) (hx : 0≤x) (_ : x≤1) (_ : 0<t)
      (e : (m:ℝ)*t+x=m+1) :
      d (m+1)*(m*G t+G x-(m+1)) ≤ m*t^4+x^4-(m+1) := by
    have z : x=(m:ℝ)+1-m*t := by linarith
    have u : m*t^4+x^4-(m+1)=m*(m+1)*(t-1)^2*(t^2+t*x+x^2+t+x+1) := by rw [z];ring
    rw [gv _ _ _ e,u,mul_left_comm (d (m+1))]
    exact mul_le_mul_of_nonneg_left (st m t x hm hx e) (by positivity)
  have q := giSum (fun x => 0≤x) (fun x => x^4) G d (fun x y => x≤y)
    (fun _ hx => hx) (fun _ _ hx ht => div_nonneg hx ht.le) pick
    (fun m t x hm _ hx _ he => by change x≤1 at hx; nlinarith)
    (fun x t _ _ => mul_pow t x 4) (fun x t _ _ => gh x t) (by norm_num) g1
    (fun t _ => by positivity) sc step univ a (fun i _ => ha i) (by simpa using h) Glo
  simpa using q

private noncomputable def d422 (u : ℝ) := if u=2 then (6:ℝ) else (3*u^2-3*u+1)/(u-1)^2

private theorem dm422 (m : ℕ) (hm : 2≤m) : 0≤d422 (m+1) ∧ d422 (m+1)≤d422 m := by
  have h2 : (2:ℝ)≤m := by exact_mod_cast hm
  have mp : (0:ℝ)<m := by linarith
  by_cases hz : m=2
  · norm_num [hz,d422]
  have h3 : (3:ℝ)≤m := by exact_mod_cast (show 3≤m by omega)
  have mp1 : (0:ℝ)<m-1 := by linarith
  unfold d422
  rw [if_neg (by linarith),if_neg (by linarith),add_sub_cancel_right]
  constructor
  · exact div_nonneg (by nlinarith) (sq_nonneg _)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 0≤(m:ℝ)^2 by positivity]

private theorem st422 (m : ℕ) (t x : ℝ) (hm : 1≤m) (hx : 0≤x) (e : (m:ℝ)*t+x=m+1) :
    d422 (m+1)*1 ≤ t^2+t*x+x^2+t+x+1 := by
  by_cases h1 : m=1
  · subst m
    norm_num [d422] at *
    rw [show x=2-t by linarith]
    nlinarith [sq_nonneg (t-1)]
  have h2 : (2:ℝ)≤m := by exact_mod_cast (show 2≤m by omega)
  have mp : (0:ℝ)<m := by linarith
  unfold d422
  rw [if_neg (by linarith),add_sub_cancel_right,mul_one,div_le_iff₀ (by positivity)]
  have A : 0≤(m:ℝ)^2-m-1 := by nlinarith
  have B : 0≤(m:ℝ)^2-m+1 := by linarith
  have aux := mul_nonneg A hx
  have auy := mul_nonneg B (sq_nonneg x)
  have z : (m:ℝ)*t=m+1-x := by linarith
  have ident : (t^2+t*x+x^2+t+x+1)*(m:ℝ)^2=
      (m+1-x)^2+(m+1-x)*m*x+(x^2+x+1)*m^2+(m+1-x)*m := by
    rw [← z]; ring
  rw [ident]
  linarith only [aux,auy]

theorem ex422 {n : ℕ} (hn : 3≤n) (a : Fin n → ℝ) (ha : ∀ i,0≤a i) (h : ∑ i,a i=(n:ℝ)) :
    (3*(n:ℝ)^2-3*n+1)*((∑ i,(a i)^2)-n) ≤ ((n:ℝ)-1)^2*((∑ i,(a i)^4)-n) := by
  have gt (x : ℝ) (hx : 1≤x) : 0≤x^2 ∧ x^2≤x^4 :=
    ⟨sq_nonneg _,by nlinarith [sq_nonneg (x^2-1)]⟩
  have q := gimin a ha h (fun x => x^2) d422 (fun _ _ => 1) (fun x t => mul_pow t x 2)
    (by norm_num) gt (by intro m t x e;rw [show x=m+1-m*t by linarith];ring)
    (fun s b _ hb => squares_lo s b hb) dm422 st422
  have hn' : (3:ℝ)≤n := by exact_mod_cast hn
  have np : (0:ℝ)<n-1 := by linarith
  unfold d422 at q
  rw [if_neg (by linarith),div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at q
  rw [mul_comm (((n:ℝ)-1)^2)]
  exact q

noncomputable def k431 (u : ℝ) : ℝ :=
  if u=2 then 2 else if u=3 then 2*(√63-7) else if u=4 then (√273-13)/2
  else 1+u^2/((u-1)*(2*u-1))

private theorem dm431 (m : ℕ) (hm : 2≤m) : 0≤k431 (m+1) ∧ k431 (m+1)≤k431 m := by
  have c : (√63) ^ 2 = 63 := Real.sq_sqrt (by norm_num)
  have d : (√273) ^ 2 = 273 := Real.sq_sqrt (by norm_num)
  have h1 : 79/10 < √63 := by nlinarith [Real.sqrt_nonneg 63]
  have h2 : √63 < 8 := by nlinarith
  have h3 : 33/2 < √273 := by nlinarith [Real.sqrt_nonneg 273]
  have h4 : √273 < 83/5 := by nlinarith
  by_cases h : m≤4
  · rcases (show m=2 ∨ m=3 ∨ m=4 by omega) with rfl|rfl|rfl <;> norm_num [k431] <;> (try constructor) <;> linarith
  have hm' : (5:ℝ)≤m := by exact_mod_cast (show 5≤m by omega)
  have mp : (0:ℝ)<m := by linarith
  have mp1 : (0:ℝ)<m-1 := by linarith
  have mp2 : (0:ℝ)<2*m-1 := by linarith
  have mp3 : (0:ℝ)<2*((m:ℝ)+1)-1 := by linarith
  unfold k431
  repeat rw [if_neg (by linarith)]
  rw [add_sub_cancel_right]
  constructor
  · positivity
  · rw [add_le_add_iff_left]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

private theorem st431 (m : ℕ) (t x : ℝ) (hm : 1≤m) (hx : 0≤x) (e : (m:ℝ)*t+x=m+1) :
    k431 (m+1)*(1+t+x) ≤ t^2+t*x+x^2+t+x+1 := by
  by_cases h1 : m=1
  · subst m
    norm_num [k431] at *
    rw [show x=2-t by linarith]
    nlinarith [sq_nonneg (t-1)]
  by_cases h2 : m=2
  · subst m
    norm_num [k431] at *
    rw [show x=3-2*t by linarith]
    nlinarith only [Real.sq_sqrt (show (0:ℝ)≤63 by norm_num), sq_nonneg (6*t+2*√63-24)]
  by_cases h3 : m=3
  · subst m
    norm_num [k431] at *
    rw [show x=4-3*t by linarith]
    nlinarith only [Real.sq_sqrt (show (0:ℝ)≤273 by norm_num),sq_nonneg (14*t+√273-35)]
  have hm' : (4:ℝ)≤m := by exact_mod_cast (show 4≤m by omega)
  have mp : (0:ℝ)<m := by linarith
  have mp' : (0:ℝ)<2*((m:ℝ)+1)-1 := by linarith
  have A : 0≤(m:ℝ)^2-3*m-1 := by nlinarith
  have B : 0≤(m:ℝ)^2-m+1 := by linarith
  have aux := mul_nonneg (mul_nonneg (show (0:ℝ)≤m+1 by positivity) A) hx
  have auy := mul_nonneg (mul_nonneg (show (0:ℝ)≤2*m+1 by positivity) B) (sq_nonneg x)
  have z : (m:ℝ)*t=m+1-x := by linarith
  have ident : (t^2+t*x+x^2+t+x+1)*(m:ℝ)^2=
      (m+1-x)^2+(m+1-x)*m*x+(x^2+x+1)*m^2+(m+1-x)*m := by
    rw [← z]; ring
  have ident' : (1+t+x)*(m:ℝ)=m+(m+1-x)+m*x := by rw [← z];ring
  unfold k431
  repeat rw [if_neg (by linarith)]
  rw [add_sub_cancel_right, show 1+((m:ℝ)+1)^2/(m*(2*(m+1)-1))=(m*(2*(m+1)-1)+(m+1)^2)/(m*(2*(m+1)-1)) by field_simp]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ mp
  rw [mul_assoc _ (1+t+x),ident']
  linarith only [aux,auy,congrArg (fun r : ℝ => r*(2*((m:ℝ)+1)-1)) ident]

theorem ex431 {n : ℕ} (hn : 2≤n) (a : Fin n → ℝ) (ha : ∀ i,0≤a i) (h : ∑ i,a i=(n:ℝ)) :
    k431 n*((∑ i,(a i)^3)-n) ≤ (∑ i,(a i)^4)-n := by
  have gt (x : ℝ) (hx : 1≤x) : 0≤x^3 ∧ x^3≤x^4 := by
    have xp : 0<x := by linarith
    exact ⟨by positivity,by rw [pow_succ x 3]; exact le_mul_of_one_le_right (by positivity) hx⟩
  have lo (s : Finset (Fin n)) (b : Fin n → ℝ) (hb : ∀ i ∈ s,0≤b i) (he : ∑ i ∈ s,b i=s.card) :
      (s.card:ℝ) ≤ ∑ i ∈ s,(b i)^3 := by
    have q := Finset.sum_le_sum (s:=s) (fun j hj => show 3*b j-2≤(b j)^3 by
      linarith only [mul_nonneg (sq_nonneg (b j-1)) (show 0≤b j+2 by linarith [hb j hj])])
    rw [sum_sub_distrib,← mul_sum,he,sum_const,nsmul_eq_mul] at q
    linarith
  exact gimin a ha h (fun x => x^3) k431 (fun t x => 1+t+x) (fun x t => mul_pow t x 3)
    (by norm_num) gt (by intro m t x e;rw [show x=m+1-m*t by linarith];ring)
    lo dm431 st431

end V34

#print axioms V34.ex422
#print axioms V34.ex431
