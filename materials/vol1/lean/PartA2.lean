import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
open Finset
namespace VolOneA

theorem cheby {n : ℕ} (f g : Fin n → ℝ)
    (h : ∀ i j, 0 ≤ (f i-f j)*(g i-g j)) :
    (∑ i, f i)*(∑ i, g i) ≤ n * ∑ i, f i*g i := by
  have hh : 0 ≤ ∑ i, ∑ j, ((f i*g i + f j*g j)-(f i*g j+f j*g i)) := by
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => by linarith [h i j]
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum,← sum_mul] at hh
  linarith

theorem ex329 {n : ℕ} (hn : 0<n) (a : Fin n → ℝ) (ha : ∀ i, 0<a i)
    (hs : ∑ i, a i = ∑ i, 1/a i) :
    ∑ i, 1/((n:ℝ)-1+(a i)^2) ≤ 1 := by
  by_cases hn1 : n=1
  · subst n
    simp at hs ⊢
    have hh : a 0 * a 0 = 1 := (eq_div_iff (ha 0).ne').mp (by simpa using hs)
    simp [pow_two,hh]
  have ht : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  let k := (n:ℝ)-1
  have hk : 0<k := sub_pos.mpr ht
  let f := fun i => a i - 1/a i
  let g := fun i => a i/(k+(a i)^2)
  let u := fun i => (a i)^2/(k+(a i)^2)
  have hu (i) : 0 ≤ u i := by unfold u; positivity
  have total : 1 ≤ ∑ i, u i := by
    by_cases he : ∃ i j, i ≠ j ∧ k ≤ a i*a j
    · obtain ⟨i,j,hij,h⟩ := he
      have h₁ : 1 ≤ u i+u j := by
        unfold u
        have hp : 0 < k+(a i)^2 := by positivity
        have hq : 0 < k+(a j)^2 := by positivity
        rw [div_add_div _ _ hp.ne' hq.ne',le_div_iff₀ (by positivity)]
        nlinarith [mul_self_le_mul_self hk.le h]
      have h₂ : ∑ l ∈ ({i,j} : Finset (Fin n)), u l ≤ ∑ l, u l :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ => hu l)
      rw [sum_pair hij] at h₂
      exact h₁.trans h₂
    have hpair (i j) : 0 ≤ (f i-f j)*(g i-g j) := by
      by_cases hij : i=j
      · subst j; simp
      have h : a i*a j ≤ k := le_of_not_ge fun hh => he ⟨i,j,hij,hh⟩
      have ord (p q) (h₁ : a q ≤ a p) (h₂ : a p*a q ≤ k) : f q ≤ f p ∧ g q ≤ g p := by
        constructor
        · exact sub_le_sub h₁ (one_div_le_one_div_of_le (ha q) h₁)
        · unfold g
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
      rcases le_total (a j) (a i) with w|w
      · obtain ⟨p,q⟩ := ord i j w h
        exact mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr q)
      · obtain ⟨p,q⟩ := ord j i w (by linarith)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr p) (sub_nonpos.mpr q)
    have hf : ∑ i, f i = 0 := by unfold f; rw [sum_sub_distrib,hs,sub_self]
    have h := cheby f g hpair
    rw [hf,zero_mul] at h
    have hp : 0 ≤ ∑ i, f i*g i := nonneg_of_mul_nonneg_right h (by positivity)
    have e (i) : f i*g i = ((n:ℝ)*u i-1)/k := by
      unfold f g u
      have hi := ha i
      field_simp
      unfold k
      ring
    simp_rw [e] at hp
    rw [← sum_div,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hp
    have hg := (le_div_iff₀ hk).mp hp
    apply le_of_mul_le_mul_left _ (show 0<(n:ℝ) by positivity)
    linarith
  have eq (i) : u i = 1-k*(1/(k+(a i)^2)) := by unfold u; field_simp
  simp_rw [eq] at total
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  change ∑ i, 1/(k+(a i)^2) ≤ 1
  apply le_of_mul_le_mul_left _ hk
  have e : k=(n:ℝ)-1 := rfl
  linarith


private theorem main326 (n s k x : ℝ) (hn : 3 ≤ n) (hs : 0<s) (hk : k=n^2-1) (hsk : s ≤ k)
    (hx : 0<x) :
    0 ≤ (1-x^2)/x * (x/(k+x^2)-n*x/(s*(1+x))-(1/n^2-n/(2*s))) := by
  have hn' : 0<n := by linarith
  have hk' : 0<k := by linarith
  have h₁ : 2*(k-x)*(1+x) ≤ n*(k+x^2)+n := by
    apply le_of_mul_le_mul_left _ (show 0<n+2 by linarith)
    rw [hk]
    linarith only [sq_nonneg ((n+2)*x-(n^2-2)), hn']
  have h₂ : 2*s*(k-x)*(1+x) ≤ n^3*(k+x^2) := by
    calc
      _ ≤ s*(n*(k+x^2)+n) := by linarith only [mul_le_mul_of_nonneg_left h₁ hs.le]
      _ ≤ k*(n*(k+x^2)+n) := mul_le_mul_of_nonneg_right hsk (by positivity)
      _ ≤ _ := by rw [hk]; linarith only [show 0 ≤ n*x^2 by positivity]
  have e : (x/(k+x^2)-n*x/(s*(1+x))-(1/n^2-n/(2*s))) =
      (x-1)*((k-x)/(n^2*(k+x^2))-n/(2*s*(1+x))) := by
    field_simp
    rw [hk]
    ring
  rw [e]
  have h₃ : (k-x)/(n^2*(k+x^2)) ≤ n/(2*s*(1+x)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [← mul_assoc]
  apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.mpr h₃)
  rw [div_mul_eq_mul_div]
  apply div_nonpos_of_nonpos_of_nonneg _ hx.le
  linarith only [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+1 by positivity)]

theorem ex326 {n : ℕ} (hn : 0<n) (a : Fin n → ℝ) (ha : ∀ i, 0<a i)
    (hs : ∑ i, a i = ∑ i, 1/a i) :
    1/(∑ i, a i) ≤ ∑ i, 1/((n:ℝ)^2+(a i)^2-1) := by
  by_cases hn1 : n=1
  · subst n
    simp at hs ⊢
    have hh : a 0 * a 0 = 1 := (eq_div_iff (ha 0).ne').mp (by simpa using hs)
    have h : a 0 = 1 := by nlinarith [ha 0]
    norm_num [h]
  by_cases hn2 : n=2
  · subst n
    rw [Fin.sum_univ_two,Fin.sum_univ_two] at hs ⊢
    have h := ha 0
    have j := ha 1
    have hp : a 0*a 1 = 1 := by
      apply mul_left_cancel₀ (show a 0+a 1 ≠ 0 by positivity)
      field_simp at hs
      linarith
    have ht : 2 ≤ a 0+a 1 := by nlinarith [sq_nonneg (a 0-a 1)]
    push_cast
    rw [div_add_div _ _ (by nlinarith) (by nlinarith),div_le_div_iff₀ (by positivity)
      (mul_pos (by nlinarith) (by nlinarith))]
    have u := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ (a 0+a 1)^2-(a 0+a 1)+2 by nlinarith)
    nlinarith [congrArg (fun x : ℝ => x^2) hp]
  haveI : NeZero n := ⟨hn.ne'⟩
  let s := ∑ i, a i
  let k := (n:ℝ)^2-1
  have h₀ : 3 ≤ (n:ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
  have hn' : 0<(n:ℝ) := by positivity
  have hk : 0<k := by unfold k; nlinarith
  have hpos : 0<s := sum_pos (fun i _ => ha i) univ_nonempty
  simp_rw [show ∀ i, (n:ℝ)^2+(a i)^2-1=k+(a i)^2 from fun i => by unfold k; ring]
  let f := fun i => 1/(k+(a i)^2)
  change 1/s ≤ ∑ i, f i
  rcases le_total s k with h|h
  · have e (i) : 0 ≤ ((n:ℝ)^2*f i - 1) - ((n:ℝ)/s)*(1-a i) -
        (1/(n:ℝ)^2-(n:ℝ)/(2*s))*(1/a i-a i) := by
      have hi := ha i
      convert main326 n s k (a i) h₀ hpos rfl h hi using 1
      unfold f
      field_simp
      unfold k
      ring
    have g := sum_nonneg (s := univ) (fun i _ => e i)
    simp only [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← hs,sub_self,mul_zero,sub_zero] at g
    change 0 ≤ (n:ℝ)^2*(∑ i, f i)-n*1-n/s*(n*1-s) at g
    rw [div_mul_eq_mul_div,le_sub_iff_add_le,zero_add,div_le_iff₀ hpos] at g
    rw [div_le_iff₀ hpos]
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 by positivity)
    linarith
  obtain ⟨i,_,hi⟩ : ∃ i ∈ univ, a i ≤ 1 := by
    by_contra he
    have hh (i) : 1 < a i := lt_of_not_ge (fun u => he ⟨i,mem_univ _,u⟩)
    have hlt : ∑ i, 1/a i < ∑ i, a i := sum_lt_sum_of_nonempty univ_nonempty fun i _ => by
      rw [div_lt_iff₀ (ha i)]
      nlinarith [hh i]
    linarith
  have hbase : 1/(n:ℝ)^2 ≤ f i := by
    apply one_div_le_one_div_of_le (by unfold k; nlinarith)
    unfold k
    nlinarith [ha i]
  rw [← add_sum_erase _ f (mem_univ i)]
  rcases le_total ((n:ℝ)^2) s with w|w
  · exact le_add_of_le_of_nonneg ((one_div_le_one_div_of_le (by positivity) w).trans hbase)
      (sum_nonneg fun j _ => by unfold f; positivity)
  have htail : ((n:ℝ)-1)*(1/(k+(n:ℝ)^4)) ≤ ∑ j ∈ univ.erase i, f j := by
    have u : ∑ _j ∈ univ.erase i, 1/(k+(n:ℝ)^4) ≤ ∑ j ∈ univ.erase i, f j := by
      apply sum_le_sum
      intro j _
      have hj : a j ≤ s := single_le_sum (f := a) (fun l _ => (ha l).le) (mem_univ j)
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [mul_self_le_mul_self (ha j).le (hj.trans w)]
    rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_sub hn,Nat.cast_one] at u
    exact u
  refine (one_div_le_one_div_of_le hk h).trans (le_trans ?_ (add_le_add hbase htail))
  rw [← mul_div_assoc,div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ hk (by positivity)]
  have g : 0 ≤ ((n:ℝ)-3)*((n:ℝ)^4-(n:ℝ)^2) :=
    mul_nonneg (by linarith) (by nlinarith [show 9 ≤ (n:ℝ)^2 by nlinarith])
  unfold k
  linarith only [g,sq_nonneg ((n:ℝ)^2-2),sq_nonneg (n:ℝ), show 9 ≤ (n:ℝ)^2 by nlinarith]

#print axioms VolOneA.cheby
#print axioms VolOneA.ex329
#print axioms VolOneA.ex326
