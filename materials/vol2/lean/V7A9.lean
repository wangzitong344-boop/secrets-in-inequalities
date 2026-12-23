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
namespace V7APP9

private theorem vertex (xs : List ℝ) (h : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 2)
    (s t : ℝ) (hs : 0 ≤ s) :
    ∃ k : ℕ, k ≤ xs.length ∧
      (s+xs.sum)*(t+(xs.map (fun x => 1/x)).sum) ≤
      (s+xs.length+k)*(t+xs.length-(k:ℝ)/2) := by
  induction xs generalizing s t with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons x xs ih =>
    have hx := h x (by simp)
    have hp : 0 < x := by linarith [hx.1]
    have ht := fun a ha => h a (List.mem_cons_of_mem x ha : a ∈ x::xs)
    obtain ⟨k,hk,hh⟩ := ih ht (s+x) (t+1/x) (by positivity)
    let S := s+xs.length+k
    let T := t+xs.length-(k:ℝ)/2
    have hS : 0 ≤ S := by dsimp [S]; positivity
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [← add_assoc s, ← add_assoc t]
    have hh' : (s+x+xs.sum)*(t+1/x+(xs.map (fun x => 1/x)).sum) ≤ (S+x)*(T+1/x) := by
      convert hh using 1
      dsimp [S,T]
      ring
    rcases le_total T (S/x) with h1|h1
    · refine ⟨k, Nat.le_succ_of_le hk, hh'.trans ?_⟩
      have hr : (S+x)*(T+1/x)-(S+1)*(T+1)=(x-1)*(T-S/x) := by field_simp; ring
      have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) (sub_nonpos.mpr h1)
      rw [← hr] at h2
      dsimp [S,T] at *
      linarith only [h2]
    · refine ⟨k+1, Nat.succ_le_succ hk, hh'.trans ?_⟩
      have hr : (S+x)*(T+1/x)-(S+2)*(T+1/2)=(x-2)*(T-(S/x)/2) := by field_simp; ring
      have h2 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2)
        (show 0 ≤ T-(S/x)/2 by linarith [show 0 ≤ S/x by positivity])
      rw [← hr] at h2
      push_cast
      dsimp [S,T] at *
      linarith only [h2]

theorem ex721_bound (m r : ℕ) (hr : r ≤ 1) (xs : List ℝ)
    (h : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 2) (hn : xs.length=2*m+r) :
    xs.sum*(xs.map (fun x => 1/x)).sum ≤ (9*(xs.length:ℝ)^2-r)/8 := by
  obtain ⟨k,hk,hu⟩ := vertex xs h 0 0 le_rfl
  simp only [zero_add] at hu
  refine hu.trans ?_
  rw [hn]
  push_cast
  rcases Nat.eq_zero_or_pos r with h0|h0
  · subst r; push_cast; nlinarith [sq_nonneg ((k:ℝ)-m)]
  · have h1 : r=1 := le_antisymm hr h0
    subst r
    push_cast
    rcases le_or_gt k m with h2 | h2
    · have h3 : (k:ℝ) ≤ m := by exact_mod_cast h2
      nlinarith [sq_nonneg ((k:ℝ)-m)]
    · have h3 : (m:ℝ)+1 ≤ k := by exact_mod_cast h2
      nlinarith [sq_nonneg ((k:ℝ)-m-1)]

theorem ex721_attain (m r : ℕ) (hr : r ≤ 1) :
    let xs : List ℝ := List.replicate m 2 ++ List.replicate (m+r) 1
    xs.length=2*m+r ∧ (∀ x ∈ xs, 1≤x ∧ x≤2) ∧
    xs.sum*(xs.map (fun x => 1/x)).sum=(9*(xs.length:ℝ)^2-r)/8 := by
  dsimp
  refine ⟨by simp; omega,?_,?_⟩
  · intro x hx
    simp at hx
    rcases hx with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  · simp [List.map_replicate,List.sum_replicate,nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos r with h0|h0
    · subst r; push_cast; ring
    · have h1 : r=1 := le_antisymm hr h0
      subst r; push_cast; ring

end V7APP9

#print axioms V7APP9.ex721_bound
#print axioms V7APP9.ex721_attain
