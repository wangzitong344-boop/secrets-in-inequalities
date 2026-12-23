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

private theorem schurWeight (w : ℝ → ℝ) (a b c : ℝ)
    (p : ∀ x, x=a ∨ x=b ∨ x=c → 0 ≤ w x)
    (ord : ∀ x y z, min a (min b c) ≤ z → z ≤ y → y ≤ x →
      w y ≤ w x ∨ w y ≤ w z) :
    0 ≤ w a*(a-b)*(a-c)+w b*(b-a)*(b-c)+w c*(c-a)*(c-b) := by
  have aux (x y z : ℝ) (u : min a (min b c) ≤ z) (v : z≤y) (s : y≤x)
      (px : 0≤w x) (pz : 0≤w z) :
      0 ≤ w x*(x-y)*(x-z)+w y*(y-x)*(y-z)+w z*(z-x)*(z-y) := by
    have h := sub_nonneg.mpr v
    have i := sub_nonneg.mpr s
    have j := sub_nonneg.mpr (v.trans s)
    rcases ord x y z u v s with r|r
    · linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr r) i) h,
        mul_nonneg px (sq_nonneg (x-y)),mul_nonneg (mul_nonneg pz j) h]
    · linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr r) i) h,
        mul_nonneg pz (sq_nonneg (y-z)),mul_nonneg (mul_nonneg px j) i]
  have ha := p a (by simp)
  have hb := p b (by simp)
  have hc := p c (by simp)
  have la : min a (min b c) ≤ a := min_le_left _ _
  have lb : min a (min b c) ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have lc : min a (min b c) ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  rcases le_total a b with i|i
  · rcases le_total b c with j|j
    · linarith only [aux c b a la i j hc ha]
    rcases le_total a c with k|k
    · linarith only [aux b c a la k j hb ha]
    · linarith only [aux b a c lc k i hb hc]
  · rcases le_total a c with j|j
    · linarith only [aux c a b lb i j hc hb]
    rcases le_total b c with k|k
    · linarith only [aux a c b lb k j ha hb]
    · linarith only [aux a b c lc k i ha hc]

theorem schur10 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    (a*b*(a+b)+b*c*(b+c)+c*a*(c+a) ≤ a^3+b^3+c^3+3*a*b*c) ∧
    (a+b-c)*(b+c-a)*(c+a-b) ≤ a*b*c := by
  have g := schurWeight id a b c (by rintro x (rfl|rfl|rfl) <;> assumption)
    (fun _ _ _ _ _ h => Or.inl h)
  simp only [id_eq] at g
  constructor <;> linarith only [g]

theorem schur11_nonpos (a b c k : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hk : k≤0) :
    0 ≤ a^k*(a-b)*(a-c)+b^k*(b-a)*(b-c)+c^k*(c-a)*(c-b) := by
  apply schurWeight (fun x => x^k)
  · rintro x (rfl|rfl|rfl) <;> positivity
  · intro x y z hz h _
    have p : 0 < z := lt_of_lt_of_le (lt_min ha (lt_min hb hc)) hz
    right
    exact Real.rpow_le_rpow_of_nonpos p h hk

theorem schur11_even (a b c : ℝ) (n : ℕ) :
    0 ≤ a^(2*n)*(a-b)*(a-c)+b^(2*n)*(b-a)*(b-c)+c^(2*n)*(c-a)*(c-b) := by
  apply schurWeight (fun x => x^(2*n))
  · intro x _
    rw [pow_mul]; positivity
  · intro x y z _ h i
    simp only [pow_mul]
    rcases le_total 0 y with u|u
    · left; exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _
    · right; exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _
open Real

private theorem counter831 (n : ℝ) (hn : 5≤n) :
    let t := √(n/(n+3))
    (2*t)^2+(n-1)*t^2=n ∧
      n*(n-1)<(2*t)^3*((n-1)*t)+(n-1)*t^3*(2*t+(n-2)*t) := by
  intro t
  have q : 0<n := by linarith
  have e : t^2=n/(n+3) := sq_sqrt (by positivity)
  constructor
  · rw [mul_pow,e]
    field_simp
    ring
  · have w : t^4=(n/(n+3))^2 := by rw [show t^4=(t^2)^2 by ring,e]
    rw [show (2*t)^3*((n-1)*t)+(n-1)*t^3*(2*t+(n-2)*t)=(n-1)*(8+n)*t^4 by ring,w]
    field_simp
    have l : 0<n-1 := by linarith
    have k : 0<2*n-9 := by linarith
    rw [lt_div_iff₀ (by positivity)]
    linarith only [mul_pos l k,mul_pos q (mul_pos l k),k]

theorem ex831_counterexample (n : ℕ) (hn : 5≤n) :
    ∃ a : ℕ → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i ∈ range n,(a i)^2) = (n:ℝ) ∧
    (n:ℝ)*(n-1) < ∑ i ∈ range n,(a i)^3*((∑ j ∈ range n,a j)-a i) := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, n=m+1 := ⟨n-1,by omega⟩
  subst n
  let t := √(((m:ℝ)+1)/(m+1+3))
  let a := fun i : ℕ => if i=m then 2*t else t
  have ha (i : ℕ) (hi : i ∈ range m) : a i=t := if_neg (mem_range.mp hi).ne
  have hb : a m=2*t := if_pos rfl
  obtain ⟨e,g⟩ := counter831 ((m:ℝ)+1) (by exact_mod_cast hn)
  change (2*t)^2+_ *t^2=_ at e
  change _ < (2*t)^3*((m+1-1:ℝ)*t)+((m:ℝ)+1-1)*t^3*(2*t+(m+1-2)*t) at g
  refine ⟨a,?_,?_,?_⟩
  · intro i
    have ht : 0 ≤ t := sqrt_nonneg _
    unfold a;split <;> positivity
  · rw [sum_range_succ,hb,sum_congr rfl (g:=fun _ => t^2) (fun i hi => congrArg (fun x : ℝ => x^2) (ha i hi)),
      sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
    linarith only [e]
  · have u : ∑ j ∈ range (m+1),a j = m*t+2*t := by
      rw [sum_range_succ,hb,sum_congr rfl (g:=fun _ => t) ha,sum_const,card_range,nsmul_eq_mul]
    rw [u,sum_range_succ,hb,sum_congr rfl (g:=fun _ => t^3*(m*t+2*t-t))
      (by intro i hi; rw [ha i hi]),sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
    linarith only [g]

end VolOneA

#print axioms VolOneA.schur10
#print axioms VolOneA.schur11_nonpos
#print axioms VolOneA.schur11_even
#print axioms VolOneA.ex831_counterexample
