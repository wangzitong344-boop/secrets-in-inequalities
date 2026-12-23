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
namespace V7APP13

noncomputable section
def E2 : List ℝ → ℝ
  | [] => 0
  | x::xs => x*xs.sum+E2 xs

def E3 : List ℝ → ℝ
  | [] => 0
  | x::xs => x*E2 xs+E3 xs

def M2 (xs : List ℝ) := (xs.map (fun x => x^2)).sum
def M3 (xs : List ℝ) := (xs.map (fun x => x^3)).sum

private theorem cs (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x) :
    xs.sum^2 ≤ xs.length*M2 xs ∧ M2 xs^2 ≤ xs.sum*M3 xs := by
  have h (u v : ℝ) :
      0 ≤ u^2*M2 xs-2*u*v*xs.sum+v^2*xs.length ∧
      0 ≤ u^2*M3 xs-2*u*v*M2 xs+v^2*xs.sum := by
    induction xs with
    | nil => simp [M2,M3]
    | cons x xs ih =>
      have hp := hx x (by simp)
      obtain ⟨h1,h2⟩ := ih (fun y hy => hx y (by simp [hy]))
      simp only [M2,M3,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one] at *
      constructor
      · nlinarith only [h1,sq_nonneg (u*x-v)]
      · nlinarith only [h2,mul_nonneg hp (sq_nonneg (u*x-v))]
  constructor
  · rcases xs with _|⟨x,xs⟩
    · simp
    · have hp : (0:ℝ) < (x::xs).length := by simp; positivity
      apply (mul_le_mul_iff_of_pos_left hp).mp
      nlinarith only [(h (x::xs).length (x::xs).sum).1]
  · have hp : 0 ≤ xs.sum := List.sum_nonneg hx
    rcases hp.eq_or_lt with h0|h0
    · have e : M2 xs=0 := by
        rw [← h0] at h
        have hh := (h (M2 xs) (M3 xs+1)).2
        nlinarith only [hh,sq_nonneg (M2 xs), mul_nonneg (sq_nonneg (M2 xs))
          (show 0 ≤ M3 xs by
            apply List.sum_nonneg
            intro x h'
            obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h'
            exact pow_nonneg (hx y hy) 3)]
      rw [← h0,e]; norm_num
    · apply (mul_le_mul_iff_of_pos_left h0).mp
      nlinarith only [(h xs.sum (M2 xs)).2]

private theorem identities (xs : List ℝ) :
    xs.sum^2=M2 xs+2*E2 xs ∧ 6*E3 xs=xs.sum^3-3*xs.sum*M2 xs+2*M3 xs := by
  induction xs with
  | nil => simp [M2,M3,E2,E3]
  | cons x xs ih =>
    obtain ⟨h1,h2⟩ := ih
    simp only [M2,M3,E2,E3,List.map_cons,List.sum_cons] at *
    constructor
    · linarith
    · linear_combination h2 - 3*x*h1

private theorem E3nonneg (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ E2 xs ∧ 0 ≤ E3 xs := by
  induction xs with
  | nil => simp [E2,E3]
  | cons x xs ih =>
    have hp := hx x (by simp)
    have ht := fun y hy => hx y (List.mem_cons_of_mem x hy : y ∈ x::xs)
    have hs := List.sum_nonneg ht
    obtain ⟨h2,h3⟩ := ih ht
    simp only [E2,E3]
    constructor <;> positivity


private theorem aug (s a u N : ℝ) (hs : 0<s) (ha : 0<a) (hN : 1≤N)
    (hc : 0 ≤ u) (h0 : a*(s^2+a) ≤ 12*s*u)
    (h1 : (N=1 ∧ 3*a≤s^2) ∨ 2 ≤ N) :
    0 ≤ 8-4*s+s^2-3*a+4*N*u := by
  have hbase : 0 ≤ 8-4*s+s^2 := by nlinarith [sq_nonneg (s-2)]
  apply (mul_le_mul_iff_of_pos_left hs).mp
  rcases h1 with ⟨e,h⟩|h
  · subst N
    rcases le_or_gt (5*s) 27 with hx|hx
    · have aux := mul_nonneg (sub_nonneg.mpr h) (by nlinarith : 0 ≤ 27*s-5*s^2)
      have hy := mul_nonneg (sq_nonneg (s-3)) (show 0≤s+6 by positivity)
      nlinarith only [h0,aux,sq_nonneg (s^2-3*a),mul_nonneg hs.le hy]
    · rcases le_or_gt 9 s with hy|hy
      · nlinarith only [h0,mul_nonneg hs.le hbase,mul_nonneg ha.le
          (show 0≤s^2-9*s by nlinarith),sq_nonneg a]
      · have hz : 0 ≤ 96-129*s+21*s^2 := by
          nlinarith only [hx,sq_nonneg (5*s-27)]
        nlinarith only [h0,sq_nonneg (2*a+s^2-9*s),mul_nonneg hs.le hz,
          mul_nonneg (show 0≤9-s by linarith) (show 0≤s^3 by positivity)]
  · have hn := mul_nonneg (sub_nonneg.mpr h) (mul_nonneg hs.le hc)
    rcases le_or_gt 9 (2*s) with hy|hy
    · nlinarith only [h0,hn,mul_nonneg hs.le hbase,mul_nonneg ha.le
        (show 0≤2*s^2-9*s by nlinarith),sq_nonneg a]
    · have hz : 0 ≤ 192-177*s+42*s^2 := by nlinarith only [sq_nonneg (84*s-177)]
      nlinarith only [h0,hn,sq_nonneg (4*a+2*s^2-9*s),mul_nonneg hs.le hz,
        mul_nonneg (show 0≤9-2*s by linarith) (show 0≤s^3 by positivity)]

theorem ex746_note (xs : List ℝ) (hn : 3 ≤ xs.length) (hx : ∀ x ∈ xs, 0 ≤ x) :
    2+M2 xs+((xs.length:ℝ)-2)*E3 xs ≥ E2 xs+xs.sum := by
  obtain ⟨h2,h3⟩ := identities xs
  obtain ⟨h4,h5⟩ := cs xs hx
  have hn' : (3:ℝ) ≤ xs.length := by exact_mod_cast hn
  have ht := (E3nonneg xs hx).2
  have hs : 0 ≤ xs.sum := List.sum_nonneg hx
  have hq : 0 ≤ M2 xs := List.sum_nonneg (by
    intro x h; obtain ⟨y,_,rfl⟩ := List.mem_map.mp h; positivity)
  rcases le_or_gt (xs.sum^2) (2*M2 xs) with hl|hl
  · nlinarith [sq_nonneg (xs.sum-2)]
  have hs' : 0 < xs.sum := by nlinarith
  have hr : (xs.sum^2-2*M2 xs)*(xs.sum^2+(xs.sum^2-2*M2 xs)) ≤ 12*xs.sum*E3 xs := by
    nlinarith only [h5,congrArg (fun t : ℝ => xs.sum*t) h3]
  have hh := aug xs.sum _ _ ((xs.length:ℝ)-2) hs' (sub_pos.mpr hl)
    (by linarith) ht hr (by
      rcases hn.eq_or_lt with h|h
      · rw [← h] at h4 ⊢; push_cast at h4 ⊢; left; constructor <;> linarith
      · right; linarith [show (4:ℝ) ≤ xs.length by exact_mod_cast h])
  linarith only [hh,h2]

end
end V7APP13

#print axioms V7APP13.ex746_note
