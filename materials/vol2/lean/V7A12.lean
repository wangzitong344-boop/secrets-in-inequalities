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
namespace V7APP12
noncomputable section
variable {n : ℕ}

private theorem cpow {k : ℝ} (hk : 0 < k) : ContinuousOn (fun t : ℝ => t^k) (Set.Ici 0) := by
  let e : Set.Ici (0:ℝ) ≃o Set.Ici (0:ℝ) := {
    toFun := fun x => ⟨(x:ℝ)^k, Real.rpow_nonneg x.property _⟩
    invFun := fun x => ⟨(x:ℝ)^k⁻¹, Real.rpow_nonneg x.property _⟩
    left_inv := fun x => Subtype.ext (Real.rpow_rpow_inv x.property hk.ne')
    right_inv := fun x => Subtype.ext (Real.rpow_inv_rpow x.property hk.ne')
    map_rel_iff' := fun {x y} => Real.rpow_le_rpow_iff x.property y.property hk }
  rw [continuousOn_iff_continuous_restrict]
  exact continuous_subtype_val.comp e.continuous

private theorem supportLine {k t x : ℝ} (hk : 1 ≤ k) (ht : 0<t) (hx : 0≤x) :
    t^k + k*(t^k/t)*(x-t) ≤ x^k := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ x/t-1 by linarith [div_nonneg hx ht.le]) hk
  rw [add_sub_cancel,Real.div_rpow hx ht.le] at h
  rw [le_div_iff₀ (Real.rpow_pos_of_pos ht k)] at h
  convert h using 1
  field_simp; ring

private theorem slope (a b k : ℝ) (hb : 0<b) (h : b<a) (hk : 1≤k) :
    a*a^k-b*b^k ≤ (a-b)*(a+b)^k := by
  have ha := hb.trans h
  have hc := (convexOn_rpow hk).secant_mono
    (show a+b ∈ Set.Ici (0:ℝ) by exact (add_pos ha hb).le)
    (show b ∈ Set.Ici (0:ℝ) by exact hb.le)
    (show a ∈ Set.Ici (0:ℝ) by exact ha.le)
    (by linarith) (by linarith) h.le
  rw [show b-(a+b) = -a by ring, show a-(a+b) = -b by ring, div_neg, div_neg,
    neg_le_neg_iff,div_le_div_iff₀ hb ha] at hc
  linarith

private theorem maxPair (a b k A B D : ℝ) (hb : 0<b) (h : b<a) (hk : 1≤k)
    (hA : 0≤A) (hB : 0≤B)
    (hm : ∀ u v : ℝ, 0≤u → 0≤v → u+v=a+b →
      A*(u*v)^k+B*(u^k+v^k)+D ≤ A*(a*b)^k+B*(a^k+b^k)+D) :
    A*(a*b)^k+B*(a^k+b^k)+D ≤ B*(a+b)^k+D := by
  have ha := hb.trans h
  have hk' : 0<k := by linarith
  let q := A*((a*b)^k/(a*b))
  let d := q*(a-b)-B*(a^k/a-b^k/b)
  have hq : 0≤q := by dsimp [q]; positivity
  have hd : d≤0 := by
    by_contra! he
    let t := min (a/2) (d/(2*(q+1)))
    have ht : 0<t := by dsimp [t]; positivity
    have ht1 : t ≤ a/2 := min_le_left _ _
    have ht2 : t ≤ d/(2*(q+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity : (0:ℝ)<2*(q+1))] at ht2
    have hs : 0 < d-q*t := by linarith
    have h1 : 0 ≤ a-t := by linarith
    have h2 : 0 ≤ b+t := by positivity
    have h3 := mul_le_mul_of_nonneg_left (supportLine hk (mul_pos ha hb) (mul_nonneg h1 h2)) hA
    have h4 := mul_le_mul_of_nonneg_left (supportLine hk ha h1) hB
    have h5 := mul_le_mul_of_nonneg_left (supportLine hk hb h2) hB
    have h6 := mul_pos (mul_pos hk' ht) hs
    dsimp [d,q] at h6
    linarith only [h3,h4,h5,h6,hm (a-t) (b+t) h1 h2 (by ring)]
  have hr := mul_le_mul_of_nonneg_left hd (mul_pos ha hb).le
  dsimp [d,q] at hr
  field_simp at hr
  apply (mul_le_mul_iff_of_pos_left (sub_pos.mpr h)).mp
  linarith only [hr,mul_le_mul_of_nonneg_left (slope a b k hb h hk) hB]

def edit (x : Fin n → ℝ) (i j : Fin n) (a b : ℝ) :=
  fun k => if k=i then a else if k=j then b else x k

def R (i j : Fin n) : Finset (Fin n) := (univ.erase i).erase j

private theorem sumPair (x : Fin n → ℝ) {i j : Fin n} (h : i ≠ j)
    (g : ℝ → ℝ) : ∑ k, g (x k) = g (x i)+g (x j)+∑ k ∈ R i j, g (x k) := by
  have hi : i ∈ (univ : Finset (Fin n)) := mem_univ i
  have hj : j ∈ univ.erase i := by simp [h.symm]
  rw [← add_sum_erase _ (fun k => g (x k)) hi, ← add_sum_erase _ (fun k => g (x k)) hj]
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


def E (k : ℝ) (p : ℕ) (x : Fin n → ℝ) :=
  ∑ t ∈ powersetCard p univ, ∏ l ∈ t, (x l)^k

private theorem symmetric (k : ℝ) (p : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    E k p x = E k p (x ∘ σ) := by
  symm
  unfold E
  apply sum_bij (fun t _ => t.map σ.toEmbedding)
  · intro t ht
    exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,(mem_powersetCard.mp ht).2]⟩
  · intro t _ u _ h
    exact map_injective σ.toEmbedding h
  · intro t ht
    refine ⟨t.map σ.symm.toEmbedding,mem_powersetCard.mpr
      ⟨subset_univ _,by rw [card_map,(mem_powersetCard.mp ht).2]⟩,?_⟩
    ext x; simp
  · intro t ht
    rw [prod_map]
    rfl

private theorem splitP (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) {i j : Fin n} (h : i ≠ j)
    (k : ℝ) (s : Finset (Finset (Fin n))) :
    ∃ A B C D : ℝ, 0≤A ∧ 0≤B ∧ 0≤C ∧ ∀ u v : ℝ,
      (∑ t ∈ s, ∏ l ∈ t, (edit x i j u v l)^k) = A*(u^k*v^k)+B*u^k+C*v^k+D := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,0,0,le_rfl,le_rfl,le_rfl,by simp⟩
  | @insert t s hs ih =>
    obtain ⟨A,B,C,D,hA,hB,hC,ih⟩ := ih
    let P := fun r : Finset (Fin n) => ∏ l ∈ r, (x l)^k
    have hP (r) : 0 ≤ P r := prod_nonneg (fun l _ => Real.rpow_nonneg (hx l) k)
    have rest (r : Finset (Fin n)) (hi : i ∉ r) (hj : j ∉ r) (u v : ℝ) :
        (∏ l ∈ r, (edit x i j u v l)^k) = P r := by
      apply prod_congr rfl
      intro l hl
      have h1 : l ≠ i := by rintro rfl; contradiction
      have h2 : l ≠ j := by rintro rfl; contradiction
      simp [edit,h1,h2]
    have ei (u v) : edit x i j u v i=u := by simp [edit]
    have ej (u v) : edit x i j u v j=v := by simp [edit,h.symm]
    by_cases hi : i ∈ t
    · by_cases hj : j ∈ t
      · refine ⟨A+P ((t.erase i).erase j), B, C, D, add_nonneg hA (hP _), hB, hC, ?_⟩
        intro u v
        have hji : j ∈ t.erase i := mem_erase.mpr ⟨h.symm,hj⟩
        rw [sum_insert hs,ih,← mul_prod_erase _ _ hi,← mul_prod_erase _ _ hji,ei,ej,
          rest ((t.erase i).erase j) (by simp) (by simp)]
        ring
      · refine ⟨A,B+P (t.erase i),C,D,hA,add_nonneg hB (hP _),hC,?_⟩
        intro u v
        rw [sum_insert hs,ih,← mul_prod_erase _ _ hi,ei,rest (t.erase i) (by simp) (by simp [hj])]
        ring
    · by_cases hj : j ∈ t
      · refine ⟨A,B,C+P (t.erase j),D,hA,hB,add_nonneg hC (hP _),?_⟩
        intro u v
        rw [sum_insert hs,ih,← mul_prod_erase _ _ hj,ej,rest (t.erase j) (by simp [hi]) (by simp)]
        ring
      · refine ⟨A,B,C,D+P t,hA,hB,hC,?_⟩
        intro u v
        rw [sum_insert hs,ih,rest _ hi hj]
        ring

private theorem pair (p : ℕ) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) {i j : Fin n} (h : i ≠ j)
    (k : ℝ) (hk : 0<k) : ∃ A B D : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → E k p (edit x i j u v) = A*(u*v)^k+B*(u^k+v^k)+D := by
  obtain ⟨A,B,C,D,hA,hB,hC,hs⟩ := splitP x hx h k (powersetCard p univ)
  have he : (edit x i j 1 0) ∘ Equiv.swap i j = edit x i j 0 1 := by
    funext l
    by_cases h1 : l=i
    · subst l; simp [edit,h.symm]
    by_cases h2 : l=j
    · subst l; simp [edit,h.symm]
    simp [edit,h1,h2,Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hb := symmetric k p (edit x i j 1 0) (Equiv.swap i j)
  rw [he] at hb
  unfold E at hb
  rw [hs,hs] at hb
  simp [Real.zero_rpow hk.ne'] at hb
  refine ⟨A,B,D,hA,hB,?_⟩
  intro u v hu hv
  unfold E
  rw [hs,Real.mul_rpow hu hv,← hb]
  ring


private theorem midConcave (a b k : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0<k) (hk1 : k ≤ 1) :
    a^k+b^k ≤ 2*((a+b)/2)^k := by
  have hki : 1 ≤ k⁻¹ := one_le_inv₀ hk |>.mpr hk1
  have h1 := (convexOn_rpow hki).2 (show a^k ∈ Set.Ici (0:ℝ) from Real.rpow_nonneg ha _)
    (show b^k ∈ Set.Ici (0:ℝ) from Real.rpow_nonneg hb _)
    (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul,Real.rpow_rpow_inv ha hk.ne',Real.rpow_rpow_inv hb hk.ne'] at h1
  have h2 := Real.rpow_le_rpow (by positivity) h1 hk.le
  rw [Real.rpow_inv_rpow (by positivity) hk.ne', show 1/2*a+1/2*b=(a+b)/2 by ring] at h2
  linarith

private theorem extremum (p : ℕ) (k : ℝ) (hk : 0 < k)
    (x : Fin n → ℝ) (hx : ∀ i, 0≤x i) (hs : ∑ i, x i = (n:ℝ)) :
    ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ ∑ i, y i = (n:ℝ) ∧ E k p x ≤ E k p y ∧
      ∀ i j, y j < y i → y j = 0 ∧ 1 < k := by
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
  have ce : ContinuousOn (E k p) S := by
    apply continuousOn_finset_sum
    intro t ht
    apply continuousOn_finset_prod
    intro i hi
    exact (cpow hk).comp (continuous_apply i).continuousOn (fun z hz => hz.1.1 i)
  obtain ⟨z,hz,hmax⟩ := cm.exists_isMaxOn ⟨x,mem x hx hs⟩ ce
  let T := S ∩ {y | E k p y=E k p z}
  have ct : IsCompact T := by
    have hT : IsClosed T :=
      cm.isClosed.inter_preimage_val_iff.mp
        (isClosed_eq (continuousOn_iff_continuous_restrict.mp ce) continuous_const)
    exact cm.of_isClosed_subset hT Set.inter_subset_left
  let sign : ℝ := if k≤1 then -1 else 1
  let V := fun y : Fin n → ℝ => sign * ∑ i, y i^2
  have cv : Continuous V := continuous_const.mul (continuous_finset_sum _ (fun i _ => (continuous_apply i).pow 2))
  obtain ⟨y,hy,hvar⟩ := ct.exists_isMaxOn ⟨z,hz,rfl⟩ cv.continuousOn
  have he : E k p y=E k p z := hy.2
  have hy0 : ∀ i, 0≤y i := hy.1.1.1
  have hys : ∑ i, y i = (n:ℝ) := hy.1.2
  refine ⟨y,hy0,hys,(hmax (mem x hx hs)).trans_eq he.symm,?_⟩
  intro i j h
  have hij : i≠j := fun e => h.ne (congrArg y e.symm)
  obtain ⟨A,B,D,hA,hB,hE⟩ := pair p y hy0 hij k hk
  have et : edit y i j (y i) (y j) = y := by
    funext l
    dsimp [edit]
    split_ifs with h₁ h₂
    · exact congrArg y h₁.symm
    · exact congrArg y h₂.symm
    · rfl
  let G := fun u v : ℝ => A*(u*v)^k+B*(u^k+v^k)+D
  have ey : E k p y=G (y i) (y j) := by
    have e := hE _ _ (hy0 i) (hy0 j)
    rwa [et] at e
  have feasible (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=y i+y j) :
      edit y i j a b ∈ S := by
    apply mem
    · intro l; dsimp [edit]; split_ifs <;> first | assumption | exact hy0 _
    · have h1 := sumEdit y hij (fun z => z) a b
      have h2 := sumPair y hij (fun z => z)
      try dsimp only at h1 h2
      linarith
  have gm (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=y i+y j) :
      G a b ≤ G (y i) (y j) := by
    change A*(a*b)^k+B*(a^k+b^k)+D ≤ _
    rw [← hE a b ha hb, ← ey, he]
    exact hmax (feasible a b ha hb hab)
  have ge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=y i+y j)
      (hr : G (y i) (y j) ≤ G a b) : sign*(a^2+b^2) ≤ sign*(y i^2+y j^2) := by
    have ht : edit y i j a b ∈ T := by
      refine ⟨feasible a b ha hb hab,?_⟩
      change E k p (edit y i j a b)=E k p z
      rw [hE a b ha hb, ← he, ey]
      exact le_antisymm (gm a b ha hb hab) hr
    have ht' : V (edit y i j a b) ≤ V y := hvar ht
    dsimp [V] at ht'
    have h1 := sumEdit y hij (fun z => z^2) a b
    have h2 := sumPair y hij (fun z => z^2)
    try dsimp only at h1 h2
    rw [h1,h2] at ht'
    linarith only [ht']
  rcases le_or_gt k 1 with hk1|hk1
  · let t := (y i+y j)/2
    have ht : 0≤t := by dsimp [t]; linarith [hy0 i,hy0 j]
    have heq : t+t=y i+y j := by dsimp [t]; ring
    have ht' : G (y i) (y j) ≤ G t t := by
      dsimp [G]
      have h1 := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (mul_nonneg (hy0 i) (hy0 j))
          (show y i*y j ≤ t*t by dsimp [t]; nlinarith [sq_nonneg (y i-y j)]) hk.le) hA
      have h2 := mul_le_mul_of_nonneg_left (midConcave (y i) (y j) k (hy0 i) (hy0 j) hk hk1) hB
      dsimp [t] at *
      linarith only [h1,h2]
    have ht'' := ge t t ht ht heq ht'
    simp only [sign,if_pos hk1,t] at ht''
    exfalso
    nlinarith only [ht'',sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne)]
  · refine ⟨?_,hk1⟩
    rcases (hy0 j).eq_or_lt with e|e
    · exact e.symm
    have ht := maxPair _ _ k A B D e h hk1.le hA hB gm
    have ht' : G (y i) (y j) ≤ G 0 (y i+y j) := by
      simpa [G,Real.zero_rpow hk.ne'] using ht
    have heq := ge 0 (y i+y j) le_rfl (add_nonneg (hy0 i) (hy0 j)) (zero_add _) ht'
    simp only [sign,if_neg (not_le.mpr hk1)] at heq
    nlinarith only [heq,mul_pos e (e.trans h)]


def value (n p r : ℕ) (k : ℝ) :=
  (r.choose p:ℝ)*((n:ℝ)/r)^(k*p)

def candidate (n : ℕ) (s : Finset (Fin n)) :=
  fun i => if i ∈ s then (n:ℝ)/s.card else 0

private theorem cand_value (n p : ℕ) (s : Finset (Fin n)) (k : ℝ) (hk : 0<k) :
    E k p (candidate n s) = value n p s.card k := by
  have hs : powersetCard p s ⊆ powersetCard p univ := by
    intro t ht
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp ht).2⟩
  unfold E value
  rw [← sum_subset hs]
  · calc
      _ = ∑ _t ∈ powersetCard p s, ((n:ℝ)/s.card)^(k*p) := by
        apply sum_congr rfl
        intro t ht
        rw [Real.rpow_mul_natCast (by positivity)]
        obtain ⟨h1,h2⟩ := mem_powersetCard.mp ht
        calc
          _ = ∏ _l ∈ t, ((n:ℝ)/s.card)^k :=
            prod_congr rfl (fun l hl => by simp [candidate,h1 hl])
          _ = _ := by rw [prod_const,h2]
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard]
  · intro t ht hu
    have hns : ¬t ⊆ s := fun h1 => hu (mem_powersetCard.mpr ⟨h1,(mem_powersetCard.mp ht).2⟩)
    obtain ⟨i,hi,hni⟩ := not_subset.mp hns
    exact prod_eq_zero hi (by simp [candidate,hni,Real.zero_rpow hk.ne'])

theorem ex735_attain (p r : ℕ) (k : ℝ) (hk : 0<k) (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = (n:ℝ) ∧ E k p x = value n p r k := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (show r ≤ (univ : Finset (Fin n)).card by simpa using hrn)
  refine ⟨candidate n s,?_,?_,by rw [cand_value n p s k hk,hs]⟩
  · intro i; dsimp [candidate]; split_ifs <;> positivity
  · have hpos : 0 < (r:ℝ) := by exact_mod_cast hr
    unfold candidate
    rw [← sum_filter,show univ.filter (fun i => i ∈ s) = s by ext; simp,sum_const,nsmul_eq_mul,hs]
    field_simp

theorem ex735_bound (p : ℕ) (k : ℝ) (hk : 0<k) (hp : 1 ≤ p) (hn : p ≤ n)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = (n:ℝ)) :
    ∃ r : ℕ, p ≤ r ∧ r ≤ n ∧ (k ≤ 1 → r=n) ∧ E k p x ≤ value n p r k := by
  obtain ⟨y,hy,hys,hm,hmax⟩ := extremum p k hk x hx hs
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  let s := univ.filter (fun i => y i ≠ 0)
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (hys.trans_ne hn'.ne')
  have hmem : i ∈ s := mem_filter.mpr ⟨mem_univ _,hi⟩
  have hcard : 0 < s.card := card_pos.mpr ⟨i,hmem⟩
  have he (j) (hj : j ∈ s) : y j = y i := by
    rcases lt_trichotomy (y j) (y i) with h|h|h
    · exact ((mem_filter.mp hj).2 (hmax i j h).1).elim
    · exact h
    · exact (hi (hmax j i h).1).elim
  have hc : y i = (n:ℝ)/s.card := by
    have hpos : 0 < (s.card:ℝ) := by exact_mod_cast hcard
    rw [eq_div_iff hpos.ne',mul_comm,← nsmul_eq_mul,← sum_const]
    rw [← sum_congr rfl he]
    have hz : ∑ j ∈ s, y j = ∑ j, y j := by
      apply sum_subset (subset_univ _)
      intro j _ hj
      by_contra h
      exact hj (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [hz,hys]
  have ey : y=candidate n s := by
    funext j
    by_cases hj : j ∈ s
    · simp only [candidate,if_pos hj]
      exact (he j hj).trans hc
    · simp only [candidate,if_neg hj]
      by_contra h
      exact hj (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [ey,cand_value n p s k hk] at hm
  rcases le_or_gt p s.card with h|h
  · refine ⟨s.card,h,by simpa using card_le_univ s,?_,hm⟩
    intro hk1
    have hfull : s=univ := by
      ext j
      simp only [s,mem_filter,mem_univ,true_and,iff_true]
      intro hz
      have hj : y j < y i := by rw [hz]; exact lt_of_le_of_ne (hy i) hi.symm
      exact (not_lt.mpr hk1) (hmax i j hj).2
    simp [hfull]
  · refine ⟨n,hn,le_rfl,fun _ => rfl,hm.trans ?_⟩
    unfold value
    rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,zero_mul]
    positivity


end
end V7APP12

#print axioms V7APP12.ex735_attain
#print axioms V7APP12.ex735_bound
