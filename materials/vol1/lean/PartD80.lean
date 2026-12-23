import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 10000000
namespace PartD80

variable {n : ℕ}
noncomputable def P (s : Finset (Fin n)) (x : Fin n → ℝ) :=
  ∑ i ∈ s, ∏ j ∈ s.erase i,x j
noncomputable def Q (s : Finset (Fin n)) (x : Fin n → ℝ) := ∑ i ∈ s,x i^2
noncomputable def F (x : Fin n → ℝ) := Q univ x+P univ x
def box (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0≤x i) ∧ ∑ i,x i=(n:ℝ)}

private theorem insertP (s : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) (hi : i∉s) :
    P (insert i s) x = (∏ j ∈ s,x j)+x i*P s x := by
  unfold P
  rw [sum_insert hi,erase_insert hi,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [erase_insert_of_ne (show i≠j from fun h => hi (h.symm ▸ hj)),prod_insert]
  exact fun h => hi (mem_of_mem_erase h)

private theorem minPair (n : ℕ) :
    ∃ x∈box n,(∀ y∈box n,F x≤F y) ∧
      ∀ y∈box n,F y≤F x → Q univ x≤Q univ y := by
  have ne : (box n).Nonempty := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  have closed : IsClosed (box n) := by
    change IsClosed ({x : Fin n → ℝ | ∀ i,0≤x i} ∩ {x | ∑ i,x i=(n:ℝ)})
    change IsClosed (Set.Ici (fun _ : Fin n => (0:ℝ)) ∩ {x | ∑ i,x i=(n:ℝ)})
    exact isClosed_Ici.inter
      (isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const)
  have cp : IsCompact (box n) := by
    apply IsCompact.of_isClosed_subset (isCompact_Icc (a:=fun _ : Fin n => (0:ℝ))
      (b:=fun _ : Fin n => (n:ℝ))) closed
    intro x hx
    exact ⟨hx.1,fun i => (single_le_sum (f:=x) (fun j _ => hx.1 j) (mem_univ i)).trans_eq hx.2⟩
  have cq : Continuous (Q (univ : Finset (Fin n))) := by
    unfold Q
    exact continuous_finset_sum _ (fun i _ => (continuous_apply i).pow 2)
  have cf : Continuous (F (n:=n)) := by
    unfold F P
    exact cq.add (continuous_finset_sum _ (fun i _ =>
      continuous_finset_prod _ (fun j _ => continuous_apply j)))
  obtain ⟨y,hy,hf⟩ := cp.exists_isMinOn ne cf.continuousOn
  have w := cp.inter_right (isClosed_le cf (continuous_const (y:=F y)))
  obtain ⟨x,hx,hm⟩ := w.exists_isMinOn ⟨y,hy,le_refl (F y)⟩ cq.continuousOn
  exact ⟨x,hx.1,fun z hz => le_trans (show F x≤F y from hx.2) (hf hz),fun z hz h => hm ⟨hz,h.trans (show F x≤F y from hx.2)⟩⟩

private theorem equalPos (x : Fin n → ℝ) (hx : x∈box n) (hf : ∀ y∈box n,F x≤F y)
    (hm : ∀ y∈box n,F y≤F x → Q univ x≤Q univ y)
    (i j : Fin n) (pi : 0<x i) (pj : 0<x j) : x i=x j := by
  by_cases e : i=j
  · rw [e]
  let s := ((univ : Finset (Fin n)).erase i).erase j
  have hi : i∉insert j s := by simp [s,e]
  have hj : j∉s := by simp [s]
  have h : insert i (insert j s)=univ := by
    unfold s
    rw [insert_erase (mem_erase.mpr ⟨Ne.symm e,mem_univ j⟩),insert_erase (mem_univ i)]
  have pair (y : Fin n → ℝ) :
      F y=Q s y+(y i+y j)^2+(y i+y j)*(∏ k ∈ s,y k)+y i*y j*(P s y-2) := by
    unfold F Q
    rw [← h,sum_insert hi,sum_insert hj,insertP _ _ _ hi,insertP _ _ _ hj,prod_insert hj]
    ring
  have aux (u v : ℝ) (hu : 0≤u) (hv : 0≤v) (eq : u+v=x i+x j) :
      ∃ y∈box n,F y=F x+(u*v-x i*x j)*(P s x-2) ∧
        Q univ y=Q univ x+u^2+v^2-x i^2-x j^2 := by
    let y := fun k => if k=i then u else if k=j then v else x k
    have yi : y i=u := by simp [y]
    have yj : y j=v := by simp [y,Ne.symm e]
    have same (k : Fin n) (hk : k∈s) : y k=x k := by
      simp [s] at hk
      simp [y,hk]
    have su : ∑ k ∈ s,y k=∑ k ∈ s,x k := sum_congr rfl same
    have qu : Q s y=Q s x := sum_congr rfl (fun k hk => congrArg (fun a : ℝ => a^2) (same k hk))
    have pu : P s y=P s x := sum_congr rfl (fun k _ =>
      prod_congr rfl (fun l hl => same l (mem_of_mem_erase hl)))
    have vu : (∏ k ∈ s,y k)=∏ k ∈ s,x k := prod_congr rfl same
    refine ⟨y,⟨?_,?_⟩,?_,?_⟩
    · intro k
      unfold y
      split_ifs <;> first | assumption | exact hx.1 k
    · rw [← hx.2,← h,sum_insert hi,sum_insert hj,sum_insert hi,sum_insert hj,yi,yj,su]
      linarith only [eq]
    · rw [pair y,pair x,qu,pu,vu,yi,yj,eq]
      ring
    · unfold Q
      rw [← h,sum_insert hi,sum_insert hj,sum_insert hi,sum_insert hj,yi,yj]
      unfold Q at qu
      rw [qu]
      ring
  obtain ⟨z,hz,g,_⟩ := aux (x i+x j) 0 (by positivity) le_rfl (by ring)
  have l : P s x≤2 := by
    apply le_of_mul_le_mul_left _ (mul_pos pi pj)
    linarith only [g,hf z hz]
  obtain ⟨y,hy,p,q⟩ := aux ((x i+x j)/2) ((x i+x j)/2) (by positivity) (by positivity) (by ring)
  have r : F y≤F x := by
    linarith only [p,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (x i-x j)) (sub_nonpos.mpr l)]
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linarith only [hm y hy r,q,sq_nonneg (x i-x j)]

noncomputable def target (n : ℕ) :=
  min (2*(n:ℝ)) (min ((n:ℝ)^2/(n-2)) ((n:ℝ)^2/(n-1)+(n/(n-1):ℝ)^(n-1)))

private theorem nozero (x : Fin n → ℝ) (e : ∀ i,x i=1) :
    F x=2*(n:ℝ) := by
  unfold F P Q
  simp [e, two_mul]

private theorem onezero (x : Fin n → ℝ) (i : Fin n) (z : x i=0)
    (eq : ∀ j,j≠i → x j=(n:ℝ)/(n-1)) (hn : 3≤n) :
    F x=(n:ℝ)^2/(n-1)+((n:ℝ)/(n-1))^(n-1) := by
  let s := (univ : Finset (Fin n)).erase i
  have ne : i∉s := by simp [s]
  have es : insert i s=univ := insert_erase (mem_univ i)
  have card : s.card=n-1 := by simp [s]
  have q : Q s x=(s.card:ℝ)*((n:ℝ)/(n-1))^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro j hj
    rw [eq j (mem_erase.mp hj).1]
  have p : (∏ j ∈ s,x j)=((n:ℝ)/(n-1))^(n-1) := by
    conv_rhs => arg 2; rw [← card]
    rw [← prod_const]
    exact prod_congr rfl (fun j hj => eq j (mem_erase.mp hj).1)
  have u : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  unfold F
  rw [← es,insertP _ _ _ ne,p,z]
  unfold Q at *
  rw [sum_insert ne,z,q,card,Nat.cast_sub (by omega),Nat.cast_one]
  have l : 0<(n:ℝ)-1 := by linarith
  simp only [zero_pow (by decide : 2≠0),zero_add,zero_mul,add_zero]
  congr 1
  field_simp; ring

private theorem twozero (x : Fin n → ℝ) (i j : Fin n) (e : i≠j) (z : x i=0) (w : x j=0) :
    F x=Q ((univ.erase i).erase j) x := by
  have p : P univ x=0 := by
    apply sum_eq_zero
    intro k _
    by_cases r : i=k
    · exact prod_eq_zero (mem_erase.mpr ⟨by exact Ne.symm (r ▸ e),mem_univ j⟩) w
    exact prod_eq_zero (mem_erase.mpr ⟨r,mem_univ i⟩) z
  unfold F
  rw [p,add_zero]
  unfold Q
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm e,mem_univ j⟩)]
  simp [z,w]

private theorem full (hn : 3≤n) (x : Fin n → ℝ) (hx : x∈box n)
    (he : ∀ i j,0<x i → 0<x j → x i=x j) : target n≤F x := by
  have u : (2:ℝ)<n := by exact_mod_cast (show 2<n by omega)
  have p : 0<(n:ℝ)-2 := by linarith
  have q : 0<(n:ℝ)-1 := by linarith
  by_cases z : ∃ i,x i=0
  · obtain ⟨i,zi⟩ := z
    by_cases w : ∃ j,j≠i ∧ x j=0
    · obtain ⟨j,e,zj⟩ := w
      rw [twozero x i j (Ne.symm e) zi zj]
      let s := ((univ : Finset (Fin n)).erase i).erase j
      have t : ∑ k ∈ s,x k=(n:ℝ) := by
        have h := hx.2
        rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ (mem_erase.mpr ⟨e,mem_univ j⟩)] at h
        simpa [s,zi,zj] using h
      have c : s.card=n-2 := by
        unfold s
        rw [card_erase_of_mem (mem_erase.mpr ⟨e,mem_univ j⟩),card_erase_of_mem (mem_univ i),
          card_univ,Fintype.card_fin]
        omega
      have l := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) x
      simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,c,t,Nat.cast_sub (show 2≤n by omega),Nat.cast_ofNat] at l
      apply le_trans (min_le_of_right_le (min_le_left _ _))
      rw [div_le_iff₀ p,mul_comm]
      exact l
    have eq (j : Fin n) (e : j≠i) : x j=(n:ℝ)/(n-1) := by
      have pos (k : Fin n) (r : k≠i) : 0<x k := lt_of_le_of_ne (hx.1 k) (fun g => w ⟨k,r,g.symm⟩)
      have t := hx.2
      rw [← add_sum_erase _ _ (mem_univ i),zi,zero_add] at t
      have g := sum_congr (rfl : univ.erase i=univ.erase i)
        (fun k hk => he k j (pos k (mem_erase.mp hk).1) (pos j e))
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
        Nat.cast_sub (by omega),Nat.cast_one] at g
      rw [eq_div_iff q.ne',mul_comm,← g,t]
    rw [onezero x i zi eq hn]
    exact min_le_of_right_le (min_le_right _ _)
  have pos (k : Fin n) : 0<x k := lt_of_le_of_ne (hx.1 k) (fun g => z ⟨k,g.symm⟩)
  have eq (j : Fin n) : x j=1 := by
    have g := sum_congr (rfl : (univ : Finset (Fin n))=univ)
      (fun k _ => he k j (pos k) (pos j))
    rw [hx.2,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at g
    apply mul_left_cancel₀ (show (n:ℝ)≠0 by linarith)
    linarith only [g]
  rw [nozero x eq]
  exact min_le_left _ _

theorem q80_lower (hn : 3≤n) (x : Fin n → ℝ) (hx : x∈box n) : target n≤F x := by
  obtain ⟨y,hy,p,q⟩ := minPair n
  exact le_trans (full hn y hy (equalPos y hy p q)) (p x hx)

theorem q80_attained (hn : 3≤n) : ∃ x∈box n,F x=target n := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have e : j≠i := by simp [j,i]
  have u : (2:ℝ)<n := by exact_mod_cast (show 2<n by omega)
  have p : 0<(n:ℝ)-2 := by linarith
  have q : 0<(n:ℝ)-1 := by linarith
  unfold target
  rcases min_choice (2*(n:ℝ)) (min ((n:ℝ)^2/(n-2)) ((n:ℝ)^2/(n-1)+((n:ℝ)/(n-1))^(n-1))) with h|h
  · rw [h]
    exact ⟨fun _ => 1,⟨fun _ => zero_le_one,by simp⟩,nozero _ (fun _ => rfl)⟩
  rw [h]
  rcases min_choice ((n:ℝ)^2/(n-2)) ((n:ℝ)^2/(n-1)+((n:ℝ)/(n-1))^(n-1)) with l|l
  · rw [l]
    let x := fun k => if k=i ∨ k=j then 0 else (n:ℝ)/(n-2)
    have zi : x i=0 := by simp [x]
    have zj : x j=0 := by simp [x]
    let s := ((univ : Finset (Fin n)).erase i).erase j
    have c : s.card=n-2 := by
      unfold s
      rw [card_erase_of_mem (mem_erase.mpr ⟨e,mem_univ j⟩),card_erase_of_mem (mem_univ i),
        card_univ,Fintype.card_fin]
      omega
    have aux (k : Fin n) (hk : k∈s) : x k=(n:ℝ)/(n-2) := by
      simp [s] at hk
      simp [x,hk]
    refine ⟨x,⟨fun k => ?_,?_⟩,?_⟩
    · unfold x; split <;> positivity
    · rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ (mem_erase.mpr ⟨e,mem_univ j⟩),
        zi,zj,zero_add,zero_add]
      change ∑ k ∈ s,x k=(n:ℝ)
      rw [sum_congr rfl aux,sum_const,nsmul_eq_mul,c,Nat.cast_sub (by omega),Nat.cast_ofNat]
      field_simp
    · rw [twozero x i j (Ne.symm e) zi zj]
      change (∑ k ∈ s,x k^2)=(n:ℝ)^2/(n-2)
      rw [sum_congr rfl (fun k hk => congrArg (fun a : ℝ => a^2) (aux k hk)),sum_const,nsmul_eq_mul,
        c,Nat.cast_sub (by omega),Nat.cast_ofNat]
      field_simp
      ring
  rw [l]
  let x := fun k => if k=i then 0 else (n:ℝ)/(n-1)
  have zi : x i=0 := by simp [x]
  have aux (k : Fin n) (hk : k≠i) : x k=(n:ℝ)/(n-1) := by simp [x,hk]
  refine ⟨x,⟨fun k => ?_,?_⟩,onezero _ i zi aux hn⟩
  · unfold x; split <;> positivity
  · rw [← add_sum_erase _ _ (mem_univ i),zi,zero_add,
      sum_congr rfl (fun k hk => aux k (mem_erase.mp hk).1),sum_const,nsmul_eq_mul,
      card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,Nat.cast_sub (by omega),Nat.cast_one]
    field_simp
end PartD80

#print axioms PartD80.q80_lower
#print axioms PartD80.q80_attained
