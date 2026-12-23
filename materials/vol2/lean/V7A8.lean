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
namespace V7APP8

private theorem chords (n : ℕ) (x : ℝ) (lo : 1≤x) (hi : x≤2) :
    x^n ≤ 1+(x-1)*(2^n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    rw [pow_succ,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right ih (show 0≤x by linarith),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)) (sub_nonneg.mpr h2)]

private theorem productBounds (xs : List ℝ) (h : ∀ x ∈ xs, 1≤x ∧ x≤2) :
    let z := (xs.map (fun x => x-1)).sum
    1+z ≤ xs.prod ∧ 2*z ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    let z := (xs.map (fun x => x-1)).sum
    obtain ⟨h1,h2⟩ : 1+z ≤ xs.prod ∧ 2*z ≤ xs.prod := ih'
    have h3 : 0 ≤ z := List.sum_nonneg (by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact sub_nonneg.mpr (h y (by simp [hy])).1)
    simp only [List.map_cons,List.sum_cons,List.prod_cons]
    change 1+(a-1+z) ≤ a*xs.prod ∧ 2*(a-1+z) ≤ a*xs.prod
    constructor
    · nlinarith [ha.1]
    · rcases le_total z 1 with h4 | h4
      · nlinarith [ha.1,ha.2]
      · nlinarith [ha.1]

private theorem powersum (xs : List ℝ) (h : ∀ x ∈ xs, 1≤x ∧ x≤2) (n : ℕ) :
    (xs.map (fun x => x^n)).sum ≤ (xs.length:ℝ)+(xs.map (fun x => x-1)).sum*(2^n-1) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ih' := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [chords n a ha.1 ha.2]

theorem ex722_bound (n : ℕ) (xs : List ℝ) (hlen : xs.length=n)
    (h : ∀ x ∈ xs, 1≤x ∧ x≤2) :
    (xs.map (fun x => x^n)).sum / xs.prod ≤ (2^n+(n:ℝ)-1)/2 := by
  have h0 : 0 < xs.prod := by
    obtain ⟨h1,h2⟩ := productBounds xs h
    have hz : 0 ≤ (xs.map (fun x => x-1)).sum := List.sum_nonneg (by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact sub_nonneg.mpr (h y hy).1)
    linarith
  have h2 : (n:ℝ)+1 ≤ 2^n := by
    clear hlen
    induction n with
    | zero => simp
    | succ n ih =>
      have ih' := ih
      push_cast
      rw [pow_succ]
      linarith [show (0:ℝ)≤n by positivity]
  let z := (xs.map (fun x => x-1)).sum
  have hs := powersum xs h n
  rw [hlen] at hs
  change _ ≤ (n:ℝ)+z*(2^n-1) at hs
  obtain ⟨h1,h3⟩ : 1+z ≤ xs.prod ∧ 2*z ≤ xs.prod := productBounds xs h
  rw [div_le_iff₀ h0]
  linarith only [hs,mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ n),
    mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ (2:ℝ)^n-1-n)]

theorem ex722_attain (m : ℕ) :
    let xs : List ℝ := 2 :: List.replicate m 1
    xs.length=m+1 ∧ (∀ x ∈ xs, 1≤x ∧ x≤2) ∧
    (xs.map (fun x => x^(m+1))).sum/xs.prod=(2^(m+1)+((m+1:ℕ):ℝ)-1)/2 := by
  simp [List.map_replicate,List.sum_replicate,List.prod_replicate]
  ring

end V7APP8

#print axioms V7APP8.ex722_bound
#print axioms V7APP8.ex722_attain
