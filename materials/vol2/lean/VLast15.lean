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
namespace VLast15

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


private theorem bern (u : ℝ) (hu : -1≤u) (n : ℕ) :
    1+(n:ℝ)*u ≤ (1+u)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith only [mul_le_mul_of_nonneg_right ih (show 0≤1+u by linarith),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg u)]

private theorem shift (X Y : ℝ) (hy : 0<Y) (h : Y<X) :
    ∃ a b : ℝ, Y≤a ∧ a≤X ∧ Y≤b ∧ b≤X ∧ a*b=X*Y ∧ X<a+b ∧ a+b<X+Y := by
  let e := min (Y/2) ((X-Y)/2)
  have he : 0<e := lt_min (by positivity) (by linarith)
  have h1 : e≤Y/2 := min_le_left _ _
  have h2 : e≤(X-Y)/2 := min_le_right _ _
  let a := X-e
  have ha : Y<a := by dsimp [a];linarith
  have ha' : a<X := by dsimp [a];linarith
  have hp := hy.trans ha
  have hx := hy.trans h
  refine ⟨a,X*Y/a,ha.le,ha'.le,?_,?_,?_,?_,?_⟩
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith
  · field_simp
  · have hb : Y≤X*Y/a := by rw [le_div_iff₀ hp];nlinarith
    dsimp [a] at hb ⊢;linarith
  · rw [← lt_sub_iff_add_lt',div_lt_iff₀ hp]
    linarith only [mul_pos (sub_pos.mpr ha') (sub_pos.mpr ha)]

private theorem grow (m : ℕ) (Z z T K B : ℝ) (hz : 0<z) (hZ : z<Z)
    (ht : 0≤T) (hk : 0≤K) (hb : 0<B) (hs : z+T < m*z) :
    (Z^2+K)*B/(Z+T)^(m*2) < (z^2+K)*B/(z+T)^(m*2) := by
  have hz' := hz.trans hZ
  have hd : 0<z+T := by positivity
  have h1 : Z/z < ((Z+T)/(z+T))^m := by
    have hu : 0<(Z-z)/(z+T) := div_pos (sub_pos.mpr hZ) hd
    have hh := bern ((Z-z)/(z+T)) (by linarith) m
    rw [show 1+(Z-z)/(z+T)=(Z+T)/(z+T) by field_simp; ring] at hh
    apply lt_of_lt_of_le _ hh
    field_simp
    rw [div_lt_div_iff₀ hz hd]
    linarith only [mul_pos (sub_pos.mpr hZ) (sub_pos.mpr hs)]
  have h2 : (Z^2+K)/(z^2+K) ≤ (Z/z)^2 := by
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hZ.le 2) hk]
  have hh := lt_of_le_of_lt h2 (pow_lt_pow_left₀ h1 (by positivity) (by decide : 2≠0))
  rw [← pow_mul,div_pow,div_lt_div_iff₀ (by positivity) (by positivity)] at hh
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_left hh hb]

theorem prac412 (hn : 1≤n) (x : Fin n → ℝ) (hx : ∀ i, 0<x i) (h : ∏ i,x i=1) :
    (n:ℝ)^(2*n-2)*(∏ i,(1+(x i)^2)) ≤ 2^n*(∑ i,x i)^(2*n-2) := by
  by_cases hn2 : 3≤n
  swap
  · rcases (show n=1 ∨ n=2 by omega) with he|he
    · subst n
      simp at h
      simp [h];norm_num
    · subst n
      rw [Fin.prod_univ_two] at h
      rw [Fin.sum_univ_two,Fin.prod_univ_two]
      norm_num
      linarith only [sq_nonneg (x 0*x 1-1),congrArg (fun u : ℝ => u*u) h,h]
  have hu : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  have hN : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  obtain ⟨i0,_,hi0⟩ := univ.exists_max_image x hu
  let S := Set.Icc (0 : Fin n → ℝ) (fun _ => x i0) ∩ {y : Fin n → ℝ | ∏ i,y i=1}
  have cm : IsCompact S := isCompact_Icc.inter_right
    (isClosed_eq (continuous_finset_prod _ (fun i _ => continuous_apply i)) continuous_const)
  have mem : x ∈ S := ⟨⟨fun i => (hx i).le, fun i => hi0 i (mem_univ i)⟩,h⟩
  have pos (y : Fin n → ℝ) (hy : y ∈ S) (i : Fin n) : 0<y i := by
    have he : ∏ j,y j=1 := hy.2
    have hh : 0 ≤ y i := hy.1.1 i
    rcases hh.eq_or_lt with h0|hlt
    · rw [prod_eq_zero (mem_univ i) h0.symm] at he
      norm_num at he
    · exact hlt
  let F := fun y : Fin n → ℝ => (∏ i,(1+(y i)^2))/(∑ i,y i)^((n-1)*2)
  have cf : ContinuousOn F S := by
    apply ContinuousOn.div
    · exact (continuous_finset_prod _ (fun i _ => continuous_const.add ((continuous_apply i).pow 2))).continuousOn
    · exact ((continuous_finset_sum _ (fun i _ => continuous_apply i)).pow _).continuousOn
    · intro y hy
      exact (pow_pos (sum_pos (fun i _ => pos y hy i) hu) _).ne'
  obtain ⟨y,hy,hmax⟩ := cm.exists_isMaxOn ⟨x,mem⟩ cf
  obtain ⟨i,_,hi⟩ := univ.exists_max_image y hu
  obtain ⟨j,_,hj⟩ := univ.exists_min_image y hu
  by_cases he : y i ≤ y j
  · have hc (k : Fin n) : y k=y i :=
      le_antisymm (hi k (mem_univ k)) (he.trans (hj k (mem_univ k)))
    have hy1 : y i=1 := by
      have hp : (y i)^n = (1:ℝ)^n := by
        have hr : ∏ k,y k=1 := hy.2
        have hq : ∏ _k : Fin n,y i=∏ k,y k := prod_congr rfl (fun k _ => (hc k).symm)
        simpa using hq.trans hr
      exact pow_left_inj₀ (pos y hy i).le zero_le_one (by omega : n≠0) |>.mp hp
    have hy' : y=fun _ => 1 := funext (fun k => (hc k).trans hy1)
    have ht : F x ≤ F y := hmax mem
    rw [hy'] at ht
    simp only [F,one_pow,prod_const,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one,
      one_add_one_eq_two] at ht
    rw [div_le_div_iff₀ (pow_pos (sum_pos (fun i _ => hx i) hu) _) (by positivity)] at ht
    rw [show 2*n-2=(n-1)*2 by omega,mul_comm ((n:ℝ)^_)]
    exact ht
  have hij : i ≠ j := by intro hh; apply he; rw [hh]
  have hyj := pos y hy j
  obtain ⟨a,b,ha,ha',hb,hb',hab,h1,h2⟩ := shift (y i) (y j) hyj (lt_of_not_ge he)
  have hy' : edit y i j a b ∈ S := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro k
      change 0≤edit y i j a b k
      dsimp [edit]
      split_ifs <;> first | exact hyj.le.trans ha | exact hyj.le.trans hb | exact (pos y hy k).le
    · intro k
      change edit y i j a b k ≤ x i0
      dsimp [edit]
      split_ifs <;> first | exact ha'.trans (hy.1.2 i) | exact hb'.trans (hy.1.2 i) | exact hy.1.2 k
    · change ∏ k, edit y i j a b k = 1
      have heq : ∏ k,y k=1 := hy.2
      have ht := prodEdit y hij (fun u => u) a b
      have hu' := prodPair y hij (fun u => u)
      try dsimp only at ht hu'
      rw [ht,hab,← hu',heq]
  let T := ∑ k ∈ R i j,y k
  let B := ∏ k ∈ R i j,(1+(y k)^2)
  have ht : 0≤T := sum_nonneg (fun k _ => (pos y hy k).le)
  have hB : 0<B := prod_pos (fun k _ => by positivity)
  have hc : (R i j).card=n-2 := by
    dsimp [R]
    rw [card_erase_of_mem (show j ∈ univ.erase i by simp [hij.symm]),card_erase_of_mem (mem_univ i),
      card_univ,Fintype.card_fin]
    omega
  have hT : a+b+T < ((n-1:ℕ):ℝ)*(a+b) := by
    have e : T ≤ ∑ _k ∈ R i j,y i := sum_le_sum (fun k _ => hi k (mem_univ k))
    rw [sum_const,nsmul_eq_mul,hc,Nat.cast_sub (by omega : 2≤n),Nat.cast_ofNat] at e
    rw [Nat.cast_sub hn,Nat.cast_one]
    have h3 : (3:ℝ)≤n := by exact_mod_cast hn2
    linarith only [e,mul_lt_mul_of_pos_left h1 (show (0:ℝ)<n-2 by linarith)]
  have hh := grow (n-1) (y i+y j) (a+b) T ((1-y i*y j)^2) B
    ((pos y hy i).trans h1) h2 ht (sq_nonneg _) hB hT
  have ht1 := sumPair y hij (fun u => u)
  have ht2 := sumEdit y hij (fun u => u) a b
  try dsimp only at ht1 ht2
  have hk : F (edit y i j a b) ≤ F y := hmax hy'
  dsimp [F] at hk
  rw [ht1,ht2,prodPair y hij (fun u => 1+u^2),prodEdit y hij (fun u => 1+u^2) a b] at hk
  have e (u v : ℝ) : (1+u^2)*(1+v^2)=(u+v)^2+(1-u*v)^2 := by ring
  rw [e a b,e (y i) (y j),hab] at hk
  exact False.elim ((not_le_of_gt hh) hk)

end
end VLast15

#print axioms VLast15.prac412
