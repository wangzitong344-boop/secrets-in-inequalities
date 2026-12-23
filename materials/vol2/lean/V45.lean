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
namespace V45
noncomputable section

variable {n : ℕ}
def edit (x : Fin n → ℝ) (i j : Fin n) (a b : ℝ) :=
  fun k => if k=i then a else if k=j then b else x k

def R (i j : Fin n) : Finset (Fin n) := (univ.erase i).erase j

private theorem sumPair (x : Fin n → ℝ) {i j : Fin n} (h : i ≠ j)
    (g : ℝ → ℝ) : ∑ k, g (x k) = g (x i)+g (x j)+∑ k ∈ R i j, g (x k) := by
  have hi : i ∈ (univ : Finset (Fin n)) := mem_univ i
  have hj : j ∈ univ.erase i := by simp [h.symm]
  rw [← add_sum_erase _ (fun k => g (x k)) hi, ← add_sum_erase _ (fun k => g (x k)) hj]
  dsimp [R]; ring

private theorem prodPair (x : Fin n → ℝ) {i j : Fin n} (h : i ≠ j)
    (g : ℝ → ℝ) : ∏ k, g (x k) = g (x i)*g (x j)*∏ k ∈ R i j, g (x k) := by
  have hi : i ∈ (univ : Finset (Fin n)) := mem_univ i
  have hj : j ∈ univ.erase i := by simp [h.symm]
  rw [← mul_prod_erase _ (fun k => g (x k)) hi, ← mul_prod_erase _ (fun k => g (x k)) hj]
  dsimp [R]; ring

private theorem sumEdit (x : Fin n → ℝ) {i j : Fin n} (h : i ≠ j)
    (g : ℝ → ℝ) (a b : ℝ) :
    ∑ k, g (edit x i j a b k) = g a+g b+∑ k ∈ R i j, g (x k) := by
  rw [sumPair _ h g]
  have h1 : edit x i j a b i = a := by simp [edit]
  have h2 : edit x i j a b j = b := by simp [edit,h.symm]
  rw [h1,h2]
  congr 1
  apply sum_congr rfl
  intro k hk
  simp [edit,(mem_erase.mp hk).1,(mem_erase.mp (mem_erase.mp hk).2).1]

private theorem prodEdit (x : Fin n → ℝ) {i j : Fin n} (h : i ≠ j)
    (g : ℝ → ℝ) (a b : ℝ) :
    ∏ k, g (edit x i j a b k) = g a*g b*∏ k ∈ R i j, g (x k) := by
  rw [prodPair _ h g]
  have h1 : edit x i j a b i = a := by simp [edit]
  have h2 : edit x i j a b j = b := by simp [edit,h.symm]
  rw [h1,h2]
  congr 1
  apply prod_congr rfl
  intro k hk
  simp [edit,(mem_erase.mp hk).1,(mem_erase.mp (mem_erase.mp hk).2).1]

private theorem shift (a b S K : ℝ) (hb : 0<b) (h : b<a) (hs : 0<S) (hk : K*(a*b)<S^2) :
    ∃ u v : ℝ, b≤u ∧ u≤a ∧ b≤v ∧ v≤a ∧ u*v=a*b ∧ u+v<a+b ∧ K*(a*b)<S*(S+(u+v)-(a+b)) := by
  obtain ⟨e,he,hl⟩ := exists_between (lt_min (sub_pos.mpr h)
    (div_pos (sub_pos.mpr hk) hs))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hl
  let u := a-e
  let v := a*b/u
  have hu : b<u := by dsimp [u];linarith
  have hu1 : u<a := by dsimp [u];linarith
  have pu := hb.trans hu
  have eq : u*v=a*b := mul_div_cancel₀ _ pu.ne'
  have hv : b<v := (lt_div_iff₀ pu).mpr (by nlinarith)
  have hv1 : v≤a := (div_le_iff₀ pu).mpr (by nlinarith)
  refine ⟨u,v,hu.le,hu1.le,hv.le,hv1,eq,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ pu.le
    linarith only [eq,mul_pos (sub_pos.mpr hu1) (sub_pos.mpr hu)]
  have t := (lt_div_iff₀ hs).mp h2
  have w : u+e=a := by unfold u;ring
  linarith only [t,mul_pos hs (sub_pos.mpr hv),show S*(u+e)=S*a by rw [w]]
private theorem strict (hn : 2≤n) (K : ℝ) (hk : K<4*((n:ℝ)-1))
    (x : Fin n → ℝ) (hx : ∀ i,0<x i) (hp : ∏ i,x i=1) :
    (n:ℝ)+K/n ≤ (∑ i,1/x i)+K/(∑ i,x i) := by
  have hn' : 0<n := by omega
  have pn : (0:ℝ)<n := by exact_mod_cast hn'
  have e : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn'⟩,mem_univ _⟩
  obtain ⟨r,_,hr⟩ := univ.exists_min_image x e
  obtain ⟨t,_,ht⟩ := univ.exists_max_image x e
  let T := Set.Icc (fun _ : Fin n => x r) (fun _ => x t) ∩ {y : Fin n → ℝ | ∏ i,y i=1}
  have cm : IsCompact T := isCompact_Icc.inter_right
    (isClosed_eq (continuous_finset_prod _ (fun i _=>continuous_apply i)) continuous_const)
  have mem : x ∈ T := ⟨⟨fun i=>hr i (mem_univ _),fun i=>ht i (mem_univ _)⟩,hp⟩
  have pos (y : Fin n→ℝ) (hy : y∈T) (i : Fin n) : 0<y i := (hx r).trans_le (hy.1.1 i)
  let F := fun y : Fin n→ℝ => (∑ i,1/y i)+K/(∑ i,y i)
  have cF : ContinuousOn F T := by
    apply ContinuousOn.add
    · apply continuousOn_finset_sum
      intro i _
      exact continuousOn_const.div (continuous_apply i).continuousOn (fun y hy => (pos y hy i).ne')
    exact continuousOn_const.div (continuous_finset_sum _ (fun i _=>continuous_apply i)).continuousOn
      (fun y hy=> (sum_pos (fun i _=>pos y hy i) e).ne')
  obtain ⟨y,hy,hm⟩ := cm.exists_isMinOn ⟨x,mem⟩ cF
  apply le_trans _ (hm mem)
  obtain ⟨i,_,hi⟩ := univ.exists_max_image y e
  obtain ⟨j,_,hj⟩ := univ.exists_min_image y e
  have ha := pos y hy i
  have hb := pos y hy j
  have py : ∏ i,y i=1 := hy.2
  by_cases eq : y i≤y j
  · have ey : ∀ k,y k=y i := fun k => le_antisymm (hi k (mem_univ _)) (eq.trans (hj k (mem_univ _)))
    have u : y i^n=1 := by simpa [ey] using py
    have h1 : y i=1 := by
      rcases lt_trichotomy (y i) 1 with h|h|h
      · have g := pow_lt_pow_left₀ h ha.le hn'.ne'
        rw [one_pow,u] at g;linarith
      · exact h
      have g := pow_lt_pow_left₀ h zero_le_one hn'.ne'
      rw [one_pow,u] at g;linarith
    have w : ∀ k,y k=1 := fun k => (ey k).trans h1
    simp [F,w]
  have l := lt_of_not_ge eq
  have ne : i≠j := fun a=> l.ne (congrArg y a.symm)
  let S := ∑ k,y k
  have hs : 0<S := sum_pos (fun k _=>pos y hy k) e
  have v : y i+((n:ℝ)-1)*y j ≤ S := by
    have q : ∑ _ ∈ univ.erase i,y j ≤ ∑ k ∈ univ.erase i,y k :=
      sum_le_sum (fun k _=>hj k (mem_univ k))
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
      Nat.cast_sub hn',Nat.cast_one] at q
    unfold S;linarith only [q,sum_erase_add univ y (mem_univ i)]
  have uu : 0 < y i+((n:ℝ)-1)*y j := by
    have hnn : (2:ℝ)≤n := by exact_mod_cast hn
    nlinarith
  have g : K*(y i*y j)<S^2 := by
    linarith only [mul_lt_mul_of_pos_right hk (mul_pos ha hb),
      pow_le_pow_left₀ uu.le v 2,sq_nonneg (y i-((n:ℝ)-1)*y j)]
  obtain ⟨u,w,hu,hu',hw,hw',hw1,hw2,hw3⟩ := shift _ _ _ _ hb l hs g
  let z := edit y i j u w
  have hz : z∈T := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro k
      change x r ≤ edit y i j u w k
      unfold edit
      split_ifs
      · exact le_trans (hy.1.1 j) hu
      · exact le_trans (hy.1.1 j) hw
      exact hy.1.1 k
    · intro k
      change edit y i j u w k ≤ x t
      unfold edit
      split_ifs
      · exact le_trans hu' (hy.1.2 i)
      · exact le_trans hw' (hy.1.2 i)
      exact hy.1.2 k
    change ∏ i,z i=1
    have val := prodEdit y ne id u w
    have val2 := prodPair y ne id
    simp only [id,hw1] at val val2
    exact val.trans (val2.symm.trans py)
  let B := ∑ i,z i
  have hB : 0<B := sum_pos (fun k _=>pos z hz k) e
  have db : B = S+(u+w)-(y i+y j) := by
    have val := sumEdit y ne id u w
    have val2 := sumPair y ne id
    simp only [id] at val val2
    unfold B z S; linarith only [val,val2]
  rw [←db] at hw3
  have q : (∑ k,1/z k) - (∑ k,1/y k) = (u+w-(y i+y j))/(y i*y j) := by
    have pu := hb.trans_le hu
    have pw := hb.trans_le hw
    unfold z
    rw [sumEdit y ne (fun a=>1/a) u w,sumPair y ne (fun a=>1/a)]
    have a : 1/u+1/w=(u+w)/(y i*y j) := by rw [←hw1];field_simp;ring
    have b : 1/y i+1/y j=(y i+y j)/(y i*y j) := by field_simp;ring
    rw [a,b,sub_div]; ring
  have f : K/B-K/S=K*(y i+y j-(u+w))/(S*B) := by
    field_simp
    rw [db]
    ring
  have u1 : K*(y i+y j-(u+w))/(S*B)<(y i+y j-(u+w))/(y i*y j) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_pos (sub_pos.mpr hw3) (sub_pos.mpr hw2)]
  have u2 : F z < F y := by
    change (∑ k,1/z k)+K/B < (∑ k,1/y k)+K/S
    rw [show u+w-(y i+y j)= -(y i+y j-(u+w)) by ring,neg_div] at q
    linarith only [q,f,u1]
  exact False.elim ((not_lt.mpr (hm hz)) u2)
theorem q45 {n : ℕ} (hn : 2≤n) (x : Fin n→ℝ) (hx : ∀ i,0<x i) (hp : ∏ i,x i=1) :
    (n:ℝ)+4-4/n ≤ (∑ i,1/x i)+4*((n:ℝ)-1)/(∑ i,x i) := by
  let C := 4*((n:ℝ)-1)
  let d := 1/(n:ℝ)-1/(∑ i,x i)
  have e (k : ℝ) (hk : k<C) : k*d ≤ (∑ i,1/x i)-n := by
    have v := strict hn k hk x hx hp
    unfold d
    simp only [div_eq_mul_inv] at *
    linarith only [v]
  have u : C*d ≤ (∑ i,1/x i)-n := by
    by_cases h : 0<d
    · by_contra! w
      obtain ⟨k,hk,hl⟩ := exists_between ((div_lt_iff₀ h).mpr w)
      exact (not_lt.mpr (e k hl)) ((div_lt_iff₀ h).mp hk)
    have v := e (C-1) (by linarith)
    exact le_trans (mul_le_mul_of_nonpos_right (sub_le_self _ zero_le_one) (le_of_not_gt h)) v
  have pn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  unfold C d at u
  simp only [div_eq_mul_inv] at *
  linarith only [u,mul_inv_cancel₀ pn.ne']
theorem q45all (hn : 0<n) (x : Fin n→ℝ) (hx : ∀ i,0<x i) (hp : ∏ i,x i=1) :
    (n:ℝ)+4-4/n ≤ (∑ i,1/x i)+4*((n:ℝ)-1)/(∑ i,x i) := by
  by_cases e : n=1
  · subst n
    simp at hp
    simp [hp]
  exact q45 (by omega) x hx hp
theorem ex239 (hn : 4≤n) (x : Fin n→ℝ) (hx : ∀ i,0<x i) (hp : ∏ i,x i=1) :
    (n:ℝ)+3 ≤ (∑ i,1/x i)+3*n/(∑ i,x i) := by
  by_cases e : n=4
  · subst n
    have u := q45 (by decide) x hx hp
    norm_num at u ⊢
    linarith only [u]
  have pn : (4:ℝ)<n := by exact_mod_cast (show 4<n by omega)
  have v := strict (by omega) (3*n) (by linarith) x hx hp
  rw [mul_div_cancel_right₀ _ (show (n:ℝ) ≠ 0 by linarith)] at v
  exact v
end
end V45

#print axioms V45.q45
#print axioms V45.q45all
#print axioms V45.ex239
