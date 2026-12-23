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
namespace V7APP11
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

private theorem umv (hn : 2 ≤ n) (F : (Fin n → ℝ) → ℝ) (hF : Continuous F)
    (hbase : 0 ≤ F (fun _ => 1))
    (hzero : ∀ y, (∀ i, 0 ≤ y i) → ∑ i, y i = (n:ℝ) → ∀ i, y i = 0 → 0 ≤ F y)
    (hslope : ∀ y, (∀ i, 0 ≤ y i) → ∀ i j, i ≠ j →
      ∃ K : ℝ, ∀ a b, a+b=y i+y j → F (edit y i j a b)-F y=K*(a*b-y i*y j))
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (h : ∑ i, x i = (n:ℝ)) : 0 ≤ F x := by
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  let S := Set.Icc (0 : Fin n → ℝ) (fun _ => (n:ℝ)) ∩
      {y : Fin n → ℝ | ∑ i, y i = (n:ℝ)}
  have mem (y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i) (hy' : ∑ i, y i = (n:ℝ)) : y ∈ S := by
    refine ⟨⟨hy,?_⟩,hy'⟩
    intro i
    change y i ≤ (n:ℝ)
    rw [← hy']
    exact single_le_sum (fun j _ => hy j) (mem_univ i)
  have cm : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const)
  obtain ⟨y,hy,hmin⟩ := cm.exists_isMinOn ⟨x,mem x hx h⟩ hF.continuousOn
  refine le_trans ?_ (hmin (mem x hx h))
  have hy0 : ∀ i, 0 ≤ y i := hy.1.1
  have hys : ∑ i, y i = (n:ℝ) := hy.2
  by_cases he : ∀ i j, y i=y j
  · have eq1 : y = (fun _ => 1) := by
      funext i
      have hc : (∑ _j : Fin n, y i) = (n:ℝ) := by
        calc
          _ = ∑ j, y j := sum_congr rfl (fun j _ => he i j)
          _ = _ := hys
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
      exact mul_left_cancel₀ hn'.ne' (hc.trans (mul_one _).symm)
    rw [eq1]; exact hbase
  push_neg at he
  obtain ⟨i,j,hne⟩ := he
  have hij : i≠j := fun h => hne (congrArg y h)
  obtain ⟨K,hK⟩ := hslope y hy0 i j hij
  have feasible (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=y i+y j) :
      edit y i j a b ∈ S := by
    apply mem
    · intro k; dsimp [edit]; split_ifs <;> first | assumption | exact hy0 _
    · have h1 := sumEdit y hij (fun z => z) a b
      have h2 := sumPair y hij (fun z => z)
      try dsimp only at h1 h2
      linarith
  rcases le_or_gt K 0 with hneg|hpos
  · rcases hneg.eq_or_lt with h0|hlt
    · have hz := feasible 0 (y i+y j) le_rfl (add_nonneg (hy0 i) (hy0 j)) (zero_add _)
      have hb := hzero _ hz.1.1 hz.2 i (by simp [edit])
      have ht := hK 0 (y i+y j) (zero_add _)
      rw [h0,zero_mul] at ht
      linarith
    · let t := (y i+y j)/2
      have ht : 0≤t := by dsimp [t]; linarith [hy0 i,hy0 j]
      have htt : t+t=y i+y j := by dsimp [t]; ring
      have hf : F y ≤ F (edit y i j t t) := hmin (feasible t t ht ht htt)
      have hd : 0 < t*t-y i*y j := by
        dsimp [t]; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
      linarith only [hf,hK t t htt,mul_neg_of_neg_of_pos hlt hd]
  · have hz := feasible 0 (y i+y j) le_rfl (add_nonneg (hy0 i) (hy0 j)) (zero_add _)
    have hb := hzero _ hz.1.1 hz.2 i (by simp [edit])
    have ht := hK 0 (y i+y j) (zero_add _)
    nlinarith only [hb,ht,mul_nonneg hpos.le (mul_nonneg (hy0 i) (hy0 j))]

theorem ex731 (hn : 2 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : ∑ i, x i = (n:ℝ)) :
    ((n:ℝ)-1)*(∑ i, x i^2)+(n:ℝ)*(∏ i, x i) ≥ (n:ℝ)^2 := by
  let F := fun y : Fin n → ℝ => ((n:ℝ)-1)*(∑ i, y i^2)+(n:ℝ)*(∏ i, y i)-(n:ℝ)^2
  apply sub_nonneg.mp
  apply umv hn F _ _ _ _ x hx h
  · exact ((continuous_const.mul (continuous_finset_sum _ (fun i _ => (continuous_apply i).pow 2))).add
      (continuous_const.mul (continuous_finset_prod _ (fun i _ => continuous_apply i)))).sub continuous_const
  · simp [F]; nlinarith
  · intro y hy hsum i hi
    let s := (univ : Finset (Fin n)).erase i
    have h1 : ∑ k ∈ s, y k = (n:ℝ) := by
      have he := add_sum_erase univ y (mem_univ i)
      rw [hi,zero_add,hsum] at he; exact he
    have h2 : ∑ k ∈ s, y k^2 = ∑ k, y k^2 := by
      have he := add_sum_erase univ (fun k => y k^2) (mem_univ i)
      dsimp only at he; rw [hi,zero_pow (by norm_num : 2 ≠ 0),zero_add] at he; exact he
    have h3 : ∏ k, y k = 0 := prod_eq_zero (mem_univ i) hi
    have hc : (s.card:ℝ) = (n:ℝ)-1 := by
      simp [s,card_erase_of_mem (mem_univ i),Nat.cast_sub (show 1 ≤ n by omega)]
    have hp := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) y
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hc,h1,h2] at hp
    dsimp [F]; rw [h3]; linarith
  · intro y hy i j hij
    refine ⟨-2*((n:ℝ)-1)+n*∏ k ∈ R i j, y k,?_⟩
    intro a b hab
    have hs := sumEdit y hij (fun z => z^2) a b
    have hp := prodEdit y hij (fun z => z) a b
    have hq := sumPair y hij (fun z => z^2)
    have hr := prodPair y hij (fun z => z)
    try dsimp only at hs hp hq hr
    dsimp [F]
    rw [hs,hp,hq,hr]
    linear_combination ((n:ℝ)-1)*(a+b+y i+y j)*hab

private theorem am (s : Finset (Fin n)) (h : 0 < s.card) (x : Fin n → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∏ i ∈ s, x i ≤ ((∑ i ∈ s, x i) / s.card)^s.card := by
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast h
  have ht := Real.geom_mean_le_arith_mean s (fun _ => 1) x (by intros; norm_num) (by simpa using hp) hx
  simp only [Real.rpow_one,one_mul,sum_const,nsmul_eq_mul,mul_one] at ht
  have hk := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg hx) _) ht s.card
  rwa [Real.rpow_inv_natCast_pow (prod_nonneg hx) h.ne'] at hk

def K (n : ℕ) (m : ℝ) := (m+1)^n-(1+m*n/((n:ℝ)-1))^(n-1)

theorem ex732 (hn : 2 ≤ n) (m : ℝ) (hm : 0<m) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : ∑ i, x i = (n:ℝ)) :
    ∏ i, (1+m*x i) ≤ (m+1)^n+K n m*((∏ i, x i)-1) := by
  let F := fun y : Fin n → ℝ => (m+1)^n+K n m*((∏ i, y i)-1)-(∏ i, (1+m*y i))
  apply sub_nonneg.mp
  apply umv hn F _ _ _ _ x hx h
  · exact (continuous_const.add (continuous_const.mul
      ((continuous_finset_prod _ (fun i _ => continuous_apply i)).sub continuous_const))).sub
      (continuous_finset_prod _ (fun i _ => continuous_const.add (continuous_const.mul (continuous_apply i))))
  · simp [F,add_comm]
  · intro y hy hsum i hi
    let s := (univ : Finset (Fin n)).erase i
    have h1 : ∑ k ∈ s, y k = (n:ℝ) := by
      have he := add_sum_erase univ y (mem_univ i)
      rw [hi,zero_add,hsum] at he; exact he
    have h2 : ∏ k ∈ s, (1+m*y k) = ∏ k, (1+m*y k) := by
      have he := mul_prod_erase univ (fun k => 1+m*y k) (mem_univ i)
      dsimp only at he; rw [hi,mul_zero,add_zero,one_mul] at he; exact he
    have h3 : ∏ k, y k = 0 := prod_eq_zero (mem_univ i) hi
    have hc : s.card=n-1 := by simp [s,card_erase_of_mem (mem_univ i)]
    have hn1 : 0 < (n:ℝ)-1 := by linarith [show (2:ℝ)≤n by exact_mod_cast hn]
    have ha := am s (by omega) (fun k => 1+m*y k) (fun k _ => by have := hy k; positivity)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum,h1,h2,hc,
      Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,add_div,div_self hn1.ne'] at ha
    dsimp [F,K]
    rw [h3]
    linarith only [ha]
  · intro y hy i j hij
    refine ⟨K n m*(∏ k ∈ R i j, y k)-m^2*(∏ k ∈ R i j, (1+m*y k)),?_⟩
    intro a b hab
    have hs := prodEdit y hij (fun z => 1+m*z) a b
    have hp := prodEdit y hij (fun z => z) a b
    have hq := prodPair y hij (fun z => 1+m*z)
    have hr := prodPair y hij (fun z => z)
    try dsimp only at hs hp hq hr
    dsimp [F]
    rw [hs,hp,hq,hr]
    linear_combination -m*(∏ k ∈ R i j, (1+m*y k))*hab

def extremal (n : ℕ) (i : Fin n) := fun j => if j=i then (0:ℝ) else n/((n:ℝ)-1)

private theorem boundary (hn : 2 ≤ n) (i : Fin n) :
    (∀ j, 0 ≤ extremal n i j) ∧ (∑ j, extremal n i j)=(n:ℝ) ∧
    (∏ j, extremal n i j)=0 ∧
    (∀ g : ℝ → ℝ, ∏ j, g (extremal n i j)=g 0*g (n/((n:ℝ)-1))^(n-1)) ∧
    (∏ j ∈ univ.erase i, extremal n i j)=(n/((n:ℝ)-1))^(n-1) := by
  have hn1 : 0 < (n:ℝ)-1 := by linarith [show (2:ℝ)≤n by exact_mod_cast hn]
  have e : extremal n i i=0 := by simp [extremal]
  have hc : (univ.erase i).card=n-1 := by simp
  have h0 : ∀ j ∈ univ.erase i, extremal n i j=n/((n:ℝ)-1) := fun j hj => by
    simp [extremal,(mem_erase.mp hj).1]
  have hg (g : ℝ → ℝ) : (∏ j ∈ univ.erase i, g (extremal n i j))=g (n/((n:ℝ)-1))^(n-1) :=
    calc
      _ = ∏ _ ∈ univ.erase i, g (n/((n:ℝ)-1)) := prod_congr rfl (fun j hj => congrArg g (h0 j hj))
      _ = _ := by rw [prod_const,hc]
  refine ⟨?_,?_,prod_eq_zero (mem_univ i) e,?_,hg (fun x => x)⟩
  · intro j; dsimp [extremal]; split_ifs <;> positivity
  · rw [← add_sum_erase _ _ (mem_univ i),e,zero_add,sum_congr rfl h0,sum_const,nsmul_eq_mul,
      hc,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    field_simp
  · intro g; rw [← mul_prod_erase _ _ (mem_univ i),e,hg]

theorem ex732_best (hn : 2 ≤ n) (m k : ℝ)
    (h : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = (n:ℝ) →
     ∏ i, (1+m*x i) ≤ (m+1)^n+k*((∏ i, x i)-1)) : k ≤ K n m := by
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨hy,hs,hp,hg,_⟩ := boundary hn i
  have h1 := h _ hy hs
  have h2 := hg (fun x => 1+m*x)
  rw [mul_zero,add_zero,one_mul,← mul_div_assoc] at h2
  rw [hp,h2] at h1
  dsimp [K]; linarith

def dropProduct (x : Fin n → ℝ) (k : Fin n) := ∏ i ∈ univ.erase k, x i

private theorem dropProduct_zero (x : Fin n → ℝ) (i : Fin n) (hi : x i = 0) :
    ∑ k, dropProduct x k = ∏ j ∈ univ.erase i, x j := by
  rw [sum_eq_single i]
  · rfl
  · intro j _ h
    exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩) hi
  · simp

private theorem splitOmit (x : Fin n → ℝ) {i j : Fin n} (h : i ≠ j) :
    ∑ k, dropProduct x k = (x i+x j)*(∏ l ∈ R i j, x l)+
      x i*x j*(∑ k ∈ R i j, ∏ l ∈ (R i j).erase k, x l) := by
  have h1 : j ∈ univ.erase i := by simp [h.symm]
  have h2 : i ∈ univ.erase j := by simp [h]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ h1]
  have h3 : dropProduct x i = x j*(∏ l ∈ R i j, x l) :=
    (mul_prod_erase _ x h1).symm
  have h4 : dropProduct x j = x i*(∏ l ∈ R i j, x l) := by
    unfold dropProduct R
    rw [← mul_prod_erase _ x h2]
    have he : (univ.erase j).erase i=(univ.erase i).erase j := by ext; simp; tauto
    rw [he]
  have h5 : ∑ k ∈ R i j, dropProduct x k = x i*x j*(∑ k ∈ R i j, ∏ l ∈ (R i j).erase k, x l) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have hi : i ∈ univ.erase k := mem_erase.mpr ⟨((mem_erase.mp (mem_erase.mp hk).2).1).symm, mem_univ _⟩
    have hj : j ∈ (univ.erase k).erase i :=
      mem_erase.mpr ⟨h.symm, mem_erase.mpr ⟨(mem_erase.mp hk).1.symm, mem_univ _⟩⟩
    unfold dropProduct
    rw [← mul_prod_erase _ x hi, ← mul_prod_erase _ x hj, mul_assoc]
    have hs : ((univ.erase k).erase i).erase j = (R i j).erase k := by
      ext l
      simp [R]; tauto
    rw [hs]
  change dropProduct x i+(dropProduct x j+∑ k ∈ R i j, dropProduct x k)=_
  rw [h3,h4,h5]; ring

def L (n : ℕ) : ℝ := n-(n/((n:ℝ)-1))^(n-1)

theorem ex734 (hn : 2 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (h : ∑ i, x i = (n:ℝ)) :
    ∑ k, dropProduct x k ≤ n+L n*((∏ i, x i)-1) := by
  let F := fun y : Fin n → ℝ => n+L n*((∏ i, y i)-1)-(∑ k, dropProduct y k)
  apply sub_nonneg.mp
  apply umv hn F _ _ _ _ x hx h
  · exact (continuous_const.add (continuous_const.mul
      ((continuous_finset_prod _ (fun i _ => continuous_apply i)).sub continuous_const))).sub
      (continuous_finset_sum _ (fun i _ => continuous_finset_prod _ (fun j _ => continuous_apply j)))
  · simp [F,dropProduct]
  · intro y hy hsum i hi
    let s := (univ : Finset (Fin n)).erase i
    have h1 : ∑ k ∈ s, y k = (n:ℝ) := by
      have he := add_sum_erase univ y (mem_univ i)
      rw [hi,zero_add,hsum] at he; exact he
    have h3 : ∏ k, y k = 0 := prod_eq_zero (mem_univ i) hi
    have hc : s.card=n-1 := by simp [s,card_erase_of_mem (mem_univ i)]
    have ha := am s (by omega) y (fun k _ => hy k)
    rw [h1,hc,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at ha
    dsimp [F,L]
    rw [h3,dropProduct_zero y i hi]
    change (∏ k ∈ univ.erase i, y k) ≤ _ at ha
    linarith only [ha]
  · intro y hy i j hij
    refine ⟨L n*(∏ k ∈ R i j, y k)-(∑ k ∈ R i j, ∏ l ∈ (R i j).erase k, y l),?_⟩
    intro a b hab
    have hp := prodEdit y hij (fun z => z) a b
    have hr := prodPair y hij (fun z => z)
    try dsimp only at hp hr
    have h0 (k) (hk : k ∈ R i j) : edit y i j a b k=y k := by
      simp [edit,(mem_erase.mp hk).1,(mem_erase.mp (mem_erase.mp hk).2).1]
    have h1 : edit y i j a b i=a := by simp [edit]
    have h2 : edit y i j a b j=b := by simp [edit,hij.symm]
    have h3 : (∏ k ∈ R i j, edit y i j a b k) = ∏ k ∈ R i j, y k := prod_congr rfl h0
    have h4 : (∑ k ∈ R i j, ∏ l ∈ (R i j).erase k, edit y i j a b l) =
        ∑ k ∈ R i j, ∏ l ∈ (R i j).erase k, y l := by
      apply sum_congr rfl
      intro k _
      exact prod_congr rfl (fun l hl => h0 l (mem_erase.mp hl).2)
    dsimp [F]
    rw [hp,hr,splitOmit _ hij,splitOmit y hij,h1,h2,h3,h4,hab]
    ring

theorem ex734_best (hn : 2 ≤ n) (k : ℝ)
    (h : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = (n:ℝ) →
     ∑ i, dropProduct x i ≤ n+k*((∏ i, x i)-1)) : k ≤ L n := by
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨hy,hs,hp,_,hg⟩ := boundary hn i
  have h1 := h _ hy hs
  rw [hp,dropProduct_zero _ i (by simp [extremal]),hg] at h1
  dsimp [L]; linarith

private theorem tangentStrict (a b : ℝ) (ha : 0<a) (hab : a<b)
    (j : ℕ) (hj : 1 ≤ j) : b^(j+1)+((j:ℝ)+1)*(a-b)*b^j < a^(j+1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with e|e
    · subst j; norm_num
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hab.ne)]
    have h1 := mul_lt_mul_of_pos_right (ih e) ha
    have h2 := mul_nonneg (mul_nonneg (sq_nonneg (a-b)) (pow_nonneg (ha.trans hab).le j))
      (show 0 ≤ (j:ℝ)+1 by positivity)
    rw [Nat.cast_succ]
    simp only [pow_succ] at h1 ⊢
    linarith only [h1,h2]

theorem ex732_pos (hn : 2 ≤ n) (m : ℝ) (hm : 0<m) : 0 < K n m := by
  have hp : 0 < (n:ℝ)-1 := by linarith [show (2:ℝ) ≤ n by exact_mod_cast hn]
  let b := 1+m*n/((n:ℝ)-1)
  have hb : m+1 < b := by
    have hq : b = m+1+m/((n:ℝ)-1) := by dsimp [b]; field_simp; ring
    rw [hq]; exact lt_add_of_pos_right _ (div_pos hm hp)
  have ht := tangentStrict (m+1) b (by positivity) hb (n-1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,sub_add_cancel,
      Nat.sub_add_cancel (by omega : 1 ≤ n)] at ht
  have he : b+n*(m+1-b)=1 := by dsimp [b]; field_simp; ring
  have hp' : b^n=b*b^(n-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [hp'] at ht
  dsimp [K]
  change 0 < (m+1)^n-b^(n-1)
  nlinarith only [ht,congrArg (fun x : ℝ => x*b^(n-1)) he]

theorem ex731_one (x : Fin 1 → ℝ) (h : ∑ i, x i = 1) :
    ((1:ℝ)-1)*(∑ i, x i^2)+(1:ℝ)*(∏ i, x i) ≥ 1^2 := by
  simpa using h.ge

end
end V7APP11

#print axioms V7APP11.ex731
#print axioms V7APP11.ex732
#print axioms V7APP11.ex732_best
#print axioms V7APP11.ex734
#print axioms V7APP11.ex734_best
#print axioms V7APP11.ex732_pos
#print axioms V7APP11.ex731_one
