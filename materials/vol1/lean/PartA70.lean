import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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

open Real
noncomputable def ps (x : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k,x i
private theorem energy (S v : ℕ → ℝ) (L : ℝ) (n : ℕ) (s0 : S 0=0) (sn : S (n+1)=S n)
    (recS : ∀ i : ℕ, 2*S (i+1)-S i-S (i+2)=L*S (i+1)) :
    (∑ i ∈ range n, (v (i+1)*S (i+1)-v i*S i)^2) =
    L*(∑ i ∈ range n, (v (i+1)*S (i+1))^2)+
      ∑ i ∈ range n,S i*S (i+1)*(v (i+1)-v i)^2 := by
  let E := fun i => v i^2*S i*(S (i+1)-S i)
  have f (i : ℕ) : (v (i+1)*S (i+1)-v i*S i)^2 =
      L*(v (i+1)*S (i+1))^2+S i*S (i+1)*(v (i+1)-v i)^2+(E (i+1)-E i) := by
    unfold E
    linear_combination v (i+1)^2*S (i+1)*recS i
  simp_rw [f]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_range_sub]
  simp [E,sn,s0]

theorem q70 (n : ℕ) (hn : 0<n) :
    let T := 1/(4*cos (π/(2*(n:ℝ)+1))^2)
    (∀ x : ℕ → ℝ, T*(∑ i ∈ range n,x i^2) ≤ (∑ i ∈ range n,ps x (i+1)^2)) ∧
    ∀ t : ℝ, (∀ x : ℕ → ℝ, t*(∑ i ∈ range n,x i^2) ≤ (∑ i ∈ range n,ps x (i+1)^2)) → t≤T := by
  let a := 2*π/(2*(n:ℝ)+1)
  let S := fun i : ℕ => (-1:ℝ)^i*sin (i*a)
  let L := 4*cos (a/2)^2
  have hπ := pi_pos
  have ha : 0<a := by unfold a; positivity
  have e : (2*(n:ℝ)+1)*a=2*π := by unfold a; field_simp
  have k : (n:ℝ)*a<π := by linarith [show 0<(n:ℝ)*a by positivity]
  have hl : 0<L := by
    have := cos_pos_of_mem_Ioo (show a/2 ∈ Set.Ioo (-(π/2)) (π/2) from
      ⟨by linarith,by linarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n by exact_mod_cast hn) ha.le]⟩)
    unfold L
    positivity
  have p (i : ℕ) (hi : 0 < i) (hi' : i≤n) : 0 < sin (i*a) := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi') ha.le) k
  have pn (i : ℕ) (hi : 0 < i) (hj : i≤n) : S i ≠ 0 := mul_ne_zero (by simp) (p i hi hj).ne'
  have s0 : S 0=0 := by simp [S]
  have sn : S (n+1)=S n := by
    unfold S
    rw [Nat.cast_succ,show ((n:ℝ)+1)*a=2*π-n*a by linarith,sin_two_pi_sub,pow_succ]
    ring
  have recS (i : ℕ) : 2*S (i+1)-S i-S (i+2)=L*S (i+1) := by
    have u : cos a=2*cos (a/2)^2-1 := by
      linarith only [show cos a=cos (a/2)^2-sin (a/2)^2 by
                       convert cos_two_mul' (a/2) using 2; ring,sin_sq (a/2)]
    have f : S i=(-1:ℝ)^i*sin (((i:ℝ)+1)*a-a) := by unfold S; congr 2; ring
    have g : S (i+2)=(-1:ℝ)^(i+2)*sin (((i:ℝ)+1)*a+a) := by unfold S; push_cast; congr 2; ring
    rw [f,g,sin_sub,sin_add,u]
    unfold L S
    rw [Nat.cast_succ,pow_succ,pow_succ]
    ring
  have eq : π/(2*(n:ℝ)+1)=a/2 := by unfold a; ring
  dsimp only
  rw [eq]
  change (∀ x : ℕ → ℝ, 1/L*(∑ i ∈ range n,x i^2) ≤ (∑ i ∈ range n,ps x (i+1)^2)) ∧
    ∀ t : ℝ, (∀ x : ℕ → ℝ, t*(∑ i ∈ range n,x i^2) ≤ (∑ i ∈ range n,ps x (i+1)^2)) → t≤1/L
  constructor
  · intro x
    let v := fun i => ps x i / S i
    have q (i : ℕ) (hi : i≤n) : v i*S i=ps x i := by
      by_cases h : i=0
      · simp [h,v,ps]
      exact div_mul_cancel₀ _ (pn i (Nat.pos_of_ne_zero h) hi)
    have d (i : ℕ) (hi : i∈range n) : v (i+1)*S (i+1)-v i*S i=x i := by
      have j := mem_range.mp hi
      rw [q _ j,q _ j.le]
      simp [ps,sum_range_succ]
    have w := energy S v L n s0 sn recS
    rw [sum_congr rfl (fun i hi => congrArg (fun r : ℝ => r^2) (d i hi)),
      sum_congr rfl (fun i hi => congrArg (fun r : ℝ => r^2) (q (i+1) (mem_range.mp hi)))] at w
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hl,w,mul_comm _ L]
    apply add_le_of_nonpos_right
    apply sum_nonpos
    intro i hi
    have j := mem_range.mp hi
    have m := p (i+1) (Nat.succ_pos i) j
    apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rcases Nat.eq_zero_or_pos i with h|h
    · simp [h,s0]
    have l := p i h j.le
    unfold S
    rw [pow_succ]
    linarith only [show 0 ≤ ((-1:ℝ)^i)^2*sin (i*a)*sin ((↑(i+1):ℝ)*a) from
      mul_nonneg (mul_nonneg (sq_nonneg _) l.le) m.le]
  · intro t ht
    let c := fun i => S (i+1)-S i
    have u (i : ℕ) : ps c i=S i := by unfold ps c; rw [sum_range_sub,s0,sub_zero]
    have w := energy S (fun _ => 1) L n s0 sn recS
    simp only [one_mul,sub_self,zero_pow (by decide : 2≠0),mul_zero,sum_const_zero,add_zero] at w
    have d := ht c
    simp_rw [u] at d
    unfold c at d
    rw [w,← mul_assoc] at d
    have q : 0<∑ i ∈ range n,S (i+1)^2 :=
      sum_pos (fun i hi => sq_pos_of_ne_zero (pn (i+1) (Nat.succ_pos i) (mem_range.mp hi)))
        (nonempty_range_iff.mpr hn.ne')
    rw [le_div_iff₀ hl]
    apply le_of_mul_le_mul_right _ q
    rw [one_mul]
    exact d


end VolOneA

#print axioms VolOneA.q70
