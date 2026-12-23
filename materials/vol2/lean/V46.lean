import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace Rev
private theorem change46 (n x y k p : ℝ) (hn : n=2 ∨ 3≤n) (hx : 1≤x) (hy : 0<y) (hu : y≤1)
    (h : x+(n-1)*y≤n) (hk : 0≤k) (he : k*n^2=8*(n-1)) (hp : p*(x+y-1)≤1) :
    k*(1-p*x*y) ≤ k*(1-p*(x+y-1))+(1/x+1/y-1-1/(x+y-1)) := by
  have px : 0<x := by linarith
  have pn : 0<n := by rcases hn with u|u <;> linarith
  have pz : 0<x+y-1 := by linarith
  have q : 0≤x+y-1-x*y := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hu)]
  have v : 8*(n-1)*(x*y) ≤ n*((x+(n-1)*y)*(x+y)) := by
    rcases hn with h2|h3
    · subst n; nlinarith [sq_nonneg (x-y)]
    have l : 0≤n^2-6*n+9 := by nlinarith [sq_nonneg (n-3)]
    have r : 0≤n*(x-y)^2+n*(n-2)*y^2-x*y := by
      linarith only [mul_nonneg (sub_nonneg.mpr h3) (sq_nonneg (x-y)),
        mul_nonneg (show 0≤n*(n-2)-3 by nlinarith) (sq_nonneg y),
        sq_nonneg (x-2*y),sq_nonneg x,sq_nonneg (x-y),sq_nonneg y, sq_nonneg (x-y*3/2),sq_nonneg (x-y/2)]
    linarith only [r,mul_nonneg l (mul_nonneg px.le hy.le)]
  have j : k*x*y ≤ x+y := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos pn)
    linarith only [v,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (show 0≤x+y by positivity)) pn.le,
      show k*n^2*(x*y)=8*(n-1)*(x*y) by rw [he]]
  have w : k*p*(x+y-1-x*y) ≤ 1/x+1/y-1-1/(x+y-1) := by
    field_simp
    apply (le_div_iff₀ (by positivity)).mpr
    have g : k*x*y*(p*(x+y-1)) ≤ x+y :=
      (mul_le_of_le_one_right (by positivity) hp).trans j
    linarith only [mul_nonneg (sub_nonneg.mpr g) q]
  linarith
private theorem merge46 {n : ℕ} (hn : (n:ℝ)=2 ∨ 3≤(n:ℝ)) (s : Finset (Fin n)) (a : Fin n → ℝ)
    (k : ℝ) (hk : 0≤k) (he : k*(n:ℝ)^2=8*((n:ℝ)-1))
    (ha : ∀ i ∈ s, 0<a i) (hs : ∑ i ∈ s,a i=s.card) :
    (∏ i ∈ s,a i)≤1 ∧ k*(1-∏ i ∈ s,a i) ≤ (∑ i ∈ s,1/a i)-s.card := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases e : ∀ i ∈ s,a i=1
    · have u : (∑ i ∈ s,1/a i)=s.card := by
        rw [sum_congr rfl (g:=fun _=> (1:ℝ)) (by intro i hi;rw [e i hi,div_one])];simp
      rw [u,prod_eq_one e]
      simp
    push_neg at e
    obtain ⟨m,hm,h0⟩ := e
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image a ⟨m,hm⟩
    obtain ⟨j,hj,hmin⟩ := s.exists_min_image a ⟨m,hm⟩
    have hc : 0<(s.card:ℝ) := by exact_mod_cast card_pos.mpr (show s.Nonempty from ⟨m,hm⟩)
    have hx : 1≤a i := by
      have g := sum_le_sum hmax
      rw [sum_const,nsmul_eq_mul,hs] at g
      nlinarith
    have hu : a j≤1 := by
      have g := sum_le_sum hmin
      rw [sum_const,nsmul_eq_mul,hs] at g
      nlinarith
    have ne : j≠i := by
      intro f
      subst j
      exact h0 (by linarith [hmin m hm,hmax m hm])
    let t := s.erase i
    have ht : j∈t := mem_erase.mpr ⟨ne,hj⟩
    have hcard : (t.card:ℝ)+1=s.card := by exact_mod_cast card_erase_add_one hi
    have hbound : a i+((n:ℝ)-1)*a j≤n := by
      have v : ∑ _ ∈ t,a j ≤ ∑ l ∈ t,a l := sum_le_sum (fun l hl => hmin l (mem_erase.mp hl).2)
      rw [sum_const,nsmul_eq_mul] at v
      have c : (s.card:ℝ)≤n := by exact_mod_cast (show s.card≤n by simpa using s.card_le_univ)
      have hsub : ∑ l ∈ t,a l + a i=s.card := (sum_erase_add _ a hi).trans hs
      nlinarith [mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr hu)]
    let z := a i+a j-1
    let b := fun l => if l=j then z else a l
    have hb : ∀ l ∈ t,0<b l := by
      intro l hl
      by_cases u : l=j
      · simp only [b,u,if_true];unfold z; linarith [ha j hj]
      simpa [b,u] using ha l (mem_erase.mp hl).2
    let r := t.erase j
    have e1 (f : ℝ→ℝ) : ∑ l ∈ s,f (a l) = (∑ l ∈ r,f (a l))+f (a j)+f (a i) := by
      rw [show r=t.erase j from rfl,sum_erase_add t (fun l=>f (a l)) ht]
      exact (sum_erase_add _ _ hi).symm
    have e2 (f : ℝ→ℝ) : ∑ l ∈ t,f (b l) = (∑ l ∈ r,f (a l))+f z := by
      rw [←sum_erase_add t (fun l=>f (b l)) ht]
      congr 1
      · exact sum_congr rfl (fun l hl => by simp [b,(mem_erase.mp hl).1])
      · simp [b]
    have hsum : ∑ l ∈ t,b l=t.card := by
      have l := e1 id
      have m1 := e2 id
      simp only [id] at l m1
      unfold z at m1
      linarith
    obtain ⟨hp,hq⟩ := ih t (erase_ssubset hi) b hb hsum
    have ep : ∏ l ∈ t,b l = (∏ l ∈ r,a l)*z := by
      rw [←prod_erase_mul t b ht]
      congr 1
      · exact prod_congr rfl (fun l hl => by simp [b,(mem_erase.mp hl).1])
      · simp [b]
    have ea : ∏ l ∈ s,a l = (∏ l ∈ r,a l)*a j*a i := by
      rw [show r=t.erase j from rfl,prod_erase_mul t a ht]
      exact (prod_erase_mul _ _ hi).symm
    rw [ep] at hp hq
    rw [ea]
    unfold z at hp hq
    have py := ha j hj
    constructor
    · have pp : 0 ≤ ∏ l ∈ r,a l := prod_nonneg (fun l hl => (ha l (mem_erase.mp (mem_erase.mp hl).2).2).le)
      linarith only [hp,mul_nonneg pp (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hu))]
    have g := change46 n (a i) (a j) k _ hn hx py hu hbound hk he hp
    rw [e2 (fun u=>1/u)] at hq
    rw [e1 (fun u=>1/u)]
    unfold z at hq
    linarith only [g,hq,hcard]
theorem q46 {n : ℕ} (h : 0<n) (a : Fin n→ℝ) (ha : ∀ i,0<a i) (hs : ∑ i,a i=n) :
    8*((n:ℝ)-1)/(n:ℝ)^2*(1-∏ i,a i) ≤ (∑ i,1/a i)-n := by
  by_cases e : n=1
  · subst n; simp at hs; simp [hs]
  have h1 : (n:ℝ)=2 ∨ 3≤(n:ℝ) := by exact_mod_cast (show n=2 ∨ 3≤n by omega)
  have hn : 0<(n:ℝ) := by exact_mod_cast h
  have k := merge46 h1 univ a (8*((n:ℝ)-1)/(n:ℝ)^2)
    (div_nonneg (mul_nonneg (by norm_num) (by rcases h1 with v|v <;> linarith)) (sq_nonneg _))
    (div_mul_cancel₀ _ (by positivity)) (fun i _ => ha i) (by simpa using hs)
  simpa using k.2
end Rev

#print axioms Rev.q46
