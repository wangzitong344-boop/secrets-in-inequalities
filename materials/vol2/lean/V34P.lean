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

private lemma posgi {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i,0<a i) (h : ∑ i,a i=(n:ℝ))
    (F : ℝ → ℝ) (k : ℝ) (hk : 0≤k)
    (fh : ∀ x t,0<x → 0<t → F (t*x)=F t*F x)
    (f1 : F 1=1) (ft : ∀ t,0<t → t≤1 → 1≤F t)
    (fp : ∀ t,0<t → 0≤F t)
    (st : ∀ (m t x : ℝ), 1≤m → 0<t → 1≤x → m*t+x=m+1 →
      k*m/(m+1)^2*(m*t^2+x^2-(m+1)) ≤ m*F t+F x-(m+1)) :
    k*(n-1:ℝ)/(n:ℝ)^2*((∑ i,(a i)^2)-n) ≤ (∑ i,F (a i))-n := by
  let d := fun x : ℝ => k*(x-1)/x^2
  have pick (s : Finset (Fin n)) (b : Fin n → ℝ) (hs : s.Nonempty) (_ : ∀ i ∈ s,0<b i)
      (hb : ∑ i ∈ s,b i=s.card) : ∃ i ∈ s, 1≤b i := by
    obtain ⟨i,hi,hm⟩ := s.exists_max_image b hs
    refine ⟨i,hi,?_⟩
    have q := sum_le_sum hm
    rw [hb,sum_const,nsmul_eq_mul] at q
    have hp : (0:ℝ)<s.card := by exact_mod_cast hs.card_pos
    nlinarith
  have sc (m : ℕ) (t x : ℝ) (hm : 2≤m) (_ : 0<x) (hx : 1≤x) (ht : 0<t)
      (e : (m:ℝ)*t+x=m+1) : d (m+1)*t^2 ≤ F t*d m := by
    have h2 : (2:ℝ)≤m := by exact_mod_cast hm
    have mp : (0:ℝ)<m := by linarith
    have ht1 : t≤1 := by nlinarith
    have d0 : 0≤d (m+1) := by dsimp [d];rw [add_sub_cancel_right]; positivity
    have dp : 0≤d m := div_nonneg (mul_nonneg hk (by linarith)) (sq_nonneg _)
    have dm : d (m+1)≤d m := by
      dsimp [d]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have z : 0≤(m:ℝ)^2-m-1 := by nlinarith
      linarith only [mul_nonneg hk z]
    calc
      _ ≤ d (m+1)*1 := mul_le_mul_of_nonneg_left (by nlinarith) d0
      _ ≤ d m := by simpa using dm
      _ ≤ F t*d m := le_mul_of_one_le_left dp (ft t ht ht1)
  have q := giSum (fun x => 0<x) F (fun x => x^2) d (fun x y => y≤x)
    (fun _ hx => hx.le) (fun _ _ => div_pos) pick
    (fun _ _ _ _ _ _ h0 _ => h0.elim id (fun hz => (lt_irrefl _ hz).elim))
    fh (fun x t _ _ => mul_pow t x 2) f1 (by norm_num) fp sc
    (fun m t x hm _ hx ht e => by
      dsimp [d]; rw [add_sub_cancel_right]; exact st m t x (by exact_mod_cast hm) ht hx e)
    univ a (fun i _ => ha i) (by simpa using h) (fun s b _ hb => squares_lo s b hb)
  simpa [d] using q

theorem ex421strong {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i,0<a i) (h : ∑ i,a i=(n:ℝ)) :
    4*(n-1:ℝ)/(n:ℝ)^2*((∑ i,(a i)^2)-n) ≤ (∑ i,1/a i)-n := by
  apply posgi a ha h (fun t => 1/t) 4 (by norm_num) (by intros; simp [div_mul_div_comm,mul_comm])
    (by norm_num) (fun t ht ht1 => (le_div_iff₀ ht).mpr (by simpa using ht1))
    (fun t ht => by positivity)
  intro m t x hm ht hx e
  have mp : 0<m := by linarith
  have xp : 0<x := by linarith
  have c : 4*m/(m+1)^2 ≤ 1/(t*x) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← e]
    nlinarith only [sq_nonneg (m*t-x)]
  have z : x=m+1-m*t := by linarith
  have v : m*t^2+x^2-(m+1)=m*(m+1)*(t-1)^2 := by rw [z]; ring
  rw [v]
  apply le_trans (mul_le_mul_of_nonneg_right c (by positivity))
  apply le_of_eq
  dsimp
  field_simp
  rw [z]
  ring

theorem ex421 {n : ℕ} (hn : 4≤n) (a : Fin n → ℝ) (ha : ∀ i,0<a i)
    (h : ∑ i,a i=(n:ℝ)) :
    3/(n:ℝ)*((∑ i,(a i)^2)-n) ≤ (∑ i,1/a i)-n := by
  apply le_trans _ (ex421strong a ha h)
  have hv : (n:ℝ) ≤ ∑ i,(a i)^2 := by simpa using squares_lo univ a (by simpa using h)
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hv)
  have hn' : (4:ℝ)≤n := by exact_mod_cast hn
  have np : (0:ℝ)<n := by linarith
  rw [div_le_div_iff₀ np (by positivity)]
  nlinarith

private lemma v434 (m t x : ℝ) (hm : 1≤m) (ht : 0<t) (hx : 1≤x) (e : m*t+x=m+1) :
    10*m/(m+1)^2 ≤ (1+1/t+1/x)/(t*x) := by
  have mp : 0<m := by linarith
  have xp : 0<x := by linarith
  let v := x/(m+1)
  have vp : 0<v := by dsimp [v]; positivity
  have uv : 1-v=m*t/(m+1) := by dsimp [v];field_simp;linarith
  have up : 0<1-v := by rw [uv]; positivity
  have q : 1+1/(1-v) ≥ 10*v*(1-v) := by
    have l : 1+v+v^2≤1/(1-v) := by
      rw [le_div_iff₀ up]
      linarith only [show 0≤v^3 by positivity]
    nlinarith only [l,sq_nonneg (22*v-9)]
  have r : 2+1/(1-v)+1/v ≥ 20*v*(1-v) := by
    have z : v*(1-v) ≤ 1/4 := by nlinarith [sq_nonneg (2*v-1)]
    have c : 4≤1/(1-v)+1/v := by
      rw [show 1/(1-v)+1/v=1/(v*(1-v)) by field_simp; ring,le_div_iff₀ (by positivity)]
      linarith
    linarith
  have u : 10*v*(1-v)*(m+1) ≤ (1+1/t+1/x)*(m+1) := by
    have h1 : m*(1/(1-v))=(m+1)/t := by rw [uv];field_simp;ring
    have h2 : 1/v=(m+1)/x := by dsimp [v];field_simp
    have h3 : (1+1/t+1/x)*(m+1)=m+1+m*(1/(1-v))+1/v := by rw [h1,h2];ring
    rw [h3]
    linarith only [mul_le_mul_of_nonneg_left q (sub_nonneg.mpr hm), r]
  rw [le_div_iff₀ (by positivity)]
  have w : 10*m/(m+1)^2*(t*x)=10*v*(1-v) := by rw [uv];dsimp [v];field_simp;ring
  rw [w]
  exact le_of_mul_le_mul_right u (by positivity)

theorem ex434 {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i,0<a i) (h : ∑ i,a i=(n:ℝ)) :
    10*(n-1:ℝ)*((∑ i,(a i)^2)-n) ≤ (n:ℝ)^2*((∑ i,1/(a i)^2)-n) := by
  by_cases hn : n=0
  · subst n; simp
  have np : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [mul_comm ((n:ℝ)^2),← div_le_iff₀ (by positivity),mul_div_right_comm]
  apply posgi a ha h (fun t => 1/t^2) 10 (by norm_num)
    (by intros; simp [mul_pow,div_mul_div_comm,mul_comm])
    (by norm_num) (fun t ht ht1 => (le_div_iff₀ (by positivity)).mpr (by nlinarith))
    (fun t ht => by positivity)
  intro m t x hm ht hx e
  have mp : 0<m := by linarith
  have xp : 0<x := by linarith
  have z : x=m+1-m*t := by linarith
  have v : m*t^2+x^2-(m+1)=m*(m+1)*(t-1)^2 := by rw [z]; ring
  rw [v]
  apply le_trans (mul_le_mul_of_nonneg_right (v434 m t x hm ht hx e) (by positivity))
  apply le_of_eq
  dsimp
  field_simp
  rw [z]
  ring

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

end V34

#print axioms V34.ex421strong
#print axioms V34.ex421
#print axioms V34.ex434
