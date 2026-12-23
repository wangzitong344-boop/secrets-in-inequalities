import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
open Finset
namespace Means
set_option maxHeartbeats 1400000
variable (x : ℕ → ℝ)
-- Ordered distinct k-tuples, so each k-set contributes k! times.
def e (s : Finset ℕ) : ℕ → ℝ
 | 0 => 1
 | k+1 => ∑ i ∈ s, x i * e (s.erase i) k
noncomputable def d (s : Finset ℕ) (k : ℕ) := e x s k / e (fun _ => 1) s k
private lemma pos (hx : ∀ i, 0<x i) (s : Finset ℕ) (k : ℕ) (hk : k ≤ s.card) :
    0 < e x s k := by
  induction k generalizing s with
  | zero => simp [e]
  | succ k ih =>
    rw [e]
    exact sum_pos (fun i hi => mul_pos (hx i) (ih _ (by rw [card_erase_of_mem hi]; omega)))
      (card_pos.mp (by omega))

private lemma remove (s : Finset ℕ) (k : ℕ) :
    ∑ i ∈ s, e x (s.erase i) k = ((s.card:ℝ)-k)*e x s k := by
  induction k generalizing s with
  | zero => simp [e]
  | succ k ih =>
    simp only [e]
    calc
      _ = ∑ j ∈ s, ∑ i ∈ s.erase j, x j * e x ((s.erase j).erase i) k := by
        rw [sum_sigma', sum_sigma']
        refine sum_bij' (fun ij _ => ⟨ij.2,ij.1⟩) (fun ij _ => ⟨ij.2,ij.1⟩) ?_ ?_ ?_ ?_ ?_
        · simp only [mem_sigma, mem_erase]; intro _ w; exact ⟨w.2.2,Ne.symm w.2.1,w.1⟩
        · simp only [mem_sigma, mem_erase]; intro _ w; exact ⟨w.2.2,Ne.symm w.2.1,w.1⟩
        · intro i _; rfl
        · intro i _; rfl
        · intro i _; rw [erase_right_comm]
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [← mul_sum, ih, card_erase_of_mem hj, Nat.cast_sub (by exact card_pos.mpr ⟨_,hj⟩)]
        push_cast
        ring

private lemma ins (i : ℕ) (s : Finset ℕ) (hi : i ∉ s) (k : ℕ) :
    e x (insert i s) (k+1) = e x s (k+1) + (k+1:ℝ)*x i*e x s k := by
  induction k generalizing s with
  | zero => simp [e, sum_insert hi,add_comm]
  | succ k ih =>
    rw [e, sum_insert hi, erase_insert hi, show e x s (k+1+1) = ∑ j ∈ s, x j * e x (s.erase j) (k+1) by rw [e]]
    have h := fun j (hj : j ∈ s) => show
      x j*e x ((insert i s).erase j) (k+1) =
      x j*e x (s.erase j) (k+1) + (k+1:ℝ)*x i*(x j*e x (s.erase j) k) by
       rw [erase_insert_of_ne (show i ≠ j from fun h => hi (h.symm ▸ hj)), ih (s.erase j) (by simp [hi])]
       ring
    rw [sum_congr rfl h, sum_add_distrib, ← mul_sum, show (∑ j ∈ s, x j * e x (s.erase j) k) = e x s (k+1) by rw [e]]
    push_cast
    ring

theorem root611 (k l : ℝ) (hk : 0<k) (hl : 0<l) :
    ∃ t : ℝ, 0<t ∧ 2*t^3+(k+l+1)*t^2-k*l=0 := by
  let f := fun t : ℝ => 2*t^3+(k+l+1)*t^2-k*l
  have a : f 0 < 0 := by dsimp [f]; nlinarith
  have b : 0 < f (k*l+1) := by
    dsimp [f]
    nlinarith [show 0 < (k*l)^3 by positivity, show 0 < (k+l+1)*(k*l+1)^2 by positivity]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ k*l+1 by positivity)
    (show ContinuousOn f _ by unfold f; fun_prop) (show (0:ℝ) ∈ Set.Icc (f 0) (f (k*l+1)) from ⟨a.le,b.le⟩)
  exact ⟨t,lt_of_le_of_ne ht.1 (by intro h; subst t; exact a.ne he),he⟩

private lemma vanish (s : Finset ℕ) (k : ℕ) (hk : s.card < k) : e x s k = 0 := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    rw [e]
    exact sum_eq_zero fun i hi => by rw [ih (s.erase i) (by have hp := card_pos.mpr (show s.Nonempty from ⟨_,hi⟩); rw [card_erase_of_mem hi];omega),mul_zero]

private lemma cov (s : Finset ℕ) (a b : ℕ → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (x i-x j)*(a i*b j-b i*a j)) :
    (∑ i ∈ s, x i * b i) * (∑ i ∈ s, a i) ≤
    (∑ i ∈ s, x i * a i) * (∑ i ∈ s, b i) := by
  have aux : ∀ i ∈ s, ∀ j ∈ s,
      x i*b i*a j + a i*(x j*b j) ≤ x i*a i*b j + b i*(x j*a j) := by
    intro i hi j hj
    linarith only [h i hi j hj]
  have v := sum_le_sum (s:=s) fun i hi => sum_le_sum (s:=s) (aux i hi)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at v
  linarith only [v]

private lemma raw (hx : ∀ i, 0 < x i) (k : ℕ) (s : Finset ℕ) (hk : k < s.card) :
    ((s.card:ℝ)-(k+1))*e x s (k+1)*e x s (k+1) ≥
    ((s.card:ℝ)-k)*e x s k*e x s (k+2) := by
  induction k generalizing s with
  | zero =>
    have h := cov x s (fun i => e x (s.erase i) 0) (fun i => e x (s.erase i) 1) (by
      intro i hi j hj
      have h1 := ins x i (s.erase i) (by simp) 0
      have h2 := ins x j (s.erase j) (by simp) 0
      rw [insert_erase hi] at h1
      rw [insert_erase hj] at h2
      simp only [show ∀ u, e x u 0 = 1 from fun _ => rfl, Nat.cast_zero] at h1 h2 ⊢
      nlinarith only [congrArg (fun z : ℝ => (x i-x j)*z) (h1.symm.trans h2), sq_nonneg (x i-x j)])
    rw [remove,remove,← e,← e] at h
    push_cast at *
    linarith only [h]
  | succ k ih =>
    by_cases h0 : s.card < k+3
    · rw [vanish x s (k+1+2) (by omega)]
      push_cast
      have r : (k:ℝ)+1<(s.card:ℝ) := by exact_mod_cast hk
      nlinarith only [mul_nonneg (sub_nonneg.mpr (show (k:ℝ)+1+1≤s.card by exact_mod_cast hk)) (sq_nonneg (e x s (k+2)))]
    have h := cov x s (fun i => e x (s.erase i) (k+1)) (fun i => e x (s.erase i) (k+2)) (by
      intro i hi j hj
      by_cases hij : i=j
      · subst j; simp
      let t := (s.erase i).erase j
      have ht : k+1 ≤ t.card := by
        dsimp [t]; rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hij,hj⟩),card_erase_of_mem hi];omega
      have hi' : insert i t = s.erase j := by
        dsimp [t];rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨hij,hi⟩)]
      have hj' : insert j t = s.erase i := insert_erase (mem_erase.mpr ⟨Ne.symm hij,hj⟩)
      have ri : i ∉ t := by simp [t]
      have rj : j ∉ t := by simp [t]
      have p := ih t ht
      have q : 0 ≤ e x t k * e x t (k+2) := by
        by_cases w : k+2 ≤ t.card
        · exact mul_nonneg (pos x hx _ _ (by omega)).le (pos x hx _ _ w).le
        · rw [vanish x t (k+2) (by omega),mul_zero]
      have w : 0 ≤ ((k:ℝ)+2)*e x t (k+1)^2-((k:ℝ)+1)*e x t k * e x t (k+2) := by
        by_cases g : t.card < k+2
        · rw [vanish x t (k+2) g,mul_zero,sub_zero];positivity
        have c : 0 < (t.card:ℝ)-(k+1) := by
          have z : (k:ℝ)+1<(t.card:ℝ) := by exact_mod_cast (show k+1<t.card by omega)
          linarith
        apply nonneg_of_mul_nonneg_left _ c
        have z : 0 ≤ e x t (k+1)^2-e x t k*e x t (k+2) := by
          apply nonneg_of_mul_nonneg_left _ c
          linarith only [p,q]
        exact mul_nonneg (by linarith only [z, mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) z,sq_nonneg (e x t (k+1))]) c.le
      dsimp only
      rw [← hi',← hj',ins x j _ rj, ins x i _ ri,ins x j _ rj, ins x i _ ri]
      push_cast
      convert mul_nonneg (sq_nonneg (x i-x j)) w using 1
      ring)
    rw [remove,remove,← e,← e] at h
    push_cast at *
    linarith only [h]

private lemma count (s : Finset ℕ) (k : ℕ) :
    e (fun _ => 1) s (k+1) = ((s.card:ℝ)-k) * e (fun _ => 1) s k := by
  rw [e]; simp only [one_mul]; exact remove _ _ _

theorem newton (hx : ∀ i, 0 < x i) (s : Finset ℕ) (k : ℕ) (hk : k+2 ≤ s.card) :
    d x s (k+2) * d x s k ≤ d x s (k+1)^2 := by
  have p := raw x hx k s (by omega)
  have u := pos (fun _ => 1) (fun _ => by norm_num) s k (by omega)
  have z : (k:ℝ)+1<s.card := by exact_mod_cast (show k+1<s.card by omega)
  have b : 0 < (s.card:ℝ)-(k+1) := by linarith
  have a : 0 < (s.card:ℝ)-k := by linarith
  unfold d
  rw [count s (k+1), count s k]
  push_cast
  rw [div_mul_div_comm,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left p (mul_pos a (pow_pos u 2)).le]

theorem maclaurin_pow (hx : ∀ i, 0 < x i) (s : Finset ℕ) (k : ℕ) (hk : k+1 ≤ s.card) :
    d x s (k+1)^k ≤ d x s k^(k+1) := by
  induction k with
  | zero => simp [d,e]
  | succ k ih =>
    have q (i : ℕ) (hi : i ≤ s.card) : 0 < d x s i :=
      div_pos (pos x hx _ _ hi) (pos _ (fun _ => one_pos) _ _ hi)
    have a := q k (by omega)
    have b := q (k+1) (by omega)
    have c := q (k+2) hk
    have p := pow_le_pow_left₀ (mul_pos c a).le (newton x hx s k hk) (k+1)
    rw [mul_pow] at p
    apply le_of_mul_le_mul_right _ (pow_pos a (k+1))
    apply le_trans p
    calc
      _ = d x s (k+1)^(k+2)*d x s (k+1)^k := by rw [← pow_mul, ← pow_add];congr 1;omega
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih (by omega)) (pow_pos b _).le

theorem maclaurin (hx : ∀ i, 0 < x i) (s : Finset ℕ) (k : ℕ)
    (h : 0<k) (hk : k+1 ≤ s.card) :
    d x s (k+1) ^ (1 / ((k:ℝ)+1)) ≤ d x s k ^ (1 / (k:ℝ)) := by
  have q (i : ℕ) (hi : i ≤ s.card) : 0 < d x s i :=
    div_pos (pos x hx _ _ hi) (pos _ (fun _ => one_pos) _ _ hi)
  have a := q k (by omega)
  have b := q (k+1) hk
  have kk : 0 < (k:ℝ) := by exact_mod_cast h
  have v := Real.rpow_le_rpow (pow_pos b k).le (maclaurin_pow x hx s k hk)
    (show (0:ℝ) ≤ 1/(k*(k+1:ℝ)) by positivity)
  rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul b.le,
      ← Real.rpow_mul a.le, Nat.cast_add, Nat.cast_one] at v
  rw [show (k:ℝ)*(1/(k*(k+1:ℝ))) = 1/(k+1:ℝ) by field_simp,
      show ((k:ℝ)+1)*(1/(k*(k+1:ℝ)))=1/(k:ℝ) by field_simp; ring] at v
  exact v

end Means

namespace Checks
theorem p14 :
    let a : ℝ := 2
    3*(a^4/(a^3+2*a^3))+a^4/(a^3+2*a^4)<4*a/3 := by norm_num
theorem p101 :
    let a : ℝ := 1
    a^6=1 ∧ 6*((2*a+1)/(a^2+a+1))>4 := by norm_num
theorem p199 :
    (2^2+1^2:ℝ)*(1^2+1^2) > ((4/3)^2+(4/3)^2)*((4/3)^2+1^2) ∧ (4/3:ℝ)*3+1=5 := by norm_num
end Checks

#print axioms Means.root611
#print axioms Means.newton
#print axioms Means.maclaurin_pow
#print axioms Means.maclaurin
#print axioms Checks.p14
#print axioms Checks.p101
#print axioms Checks.p199
