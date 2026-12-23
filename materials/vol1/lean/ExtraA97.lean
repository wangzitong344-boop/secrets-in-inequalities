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

namespace Note118
noncomputable def F (m x : ℝ) := m/x + 4*x/(1-x)^2
noncomputable def G (m x : ℝ) := 4*x^2*(1+x)-m*(1-x)^3
theorem tang (m x y : ℝ) (hm : 0≤m) (hx : 0<x) (hx' : x<1) (hy : 0<y) (hy' : y<1)
    (h : 0≤G m y*(x-y)) : F m y ≤ F m x := by
  have xp := sub_pos.mpr hx'
  have yp := sub_pos.mpr hy'
  have e : F m x-F m y = G m y*(x-y)/(y^2*(1-y)^3)
       +m*(x-y)^2/(x*y^2)+4*(x-y)^2*(2-x-x*y)/((1-x)^2*(1-y)^3) := by
    unfold F G
    field_simp
    ring
  apply sub_nonneg.mp
  rw [e]
  have hh : 0 ≤ 2-x-x*y := by nlinarith
  exact add_nonneg (add_nonneg (div_nonneg h (by positivity)) (by positivity)) (by positivity)
theorem small (m : ℝ) (hm : 0≤m) (hm' : m≤12) (x : ℝ) (hx : 1/2≤x) (hx' : x<1) :
    2*(m+2)+4 = F m (1/2) ∧ F m (1/2) ≤ F m x := by
  refine ⟨by unfold F; ring,tang m x _ hm (by linarith) hx' (by norm_num) (by norm_num) ?_⟩
  exact mul_nonneg (by unfold G; linarith) (by linarith)
theorem large (m : ℝ) (hm : 12<m) : ∃ y : ℝ, 1/2<y ∧ y<1 ∧ G m y=0 ∧
    (∀ x, 1/2≤x → x<1 → F m y ≤ F m x) ∧ (∀ z, 1/2<z → G m z=0 → z=y) := by
  have hc : Continuous (G m) := by unfold G; fun_prop
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc (by norm_num : (1:ℝ)/2 ≤ 1)
    hc.continuousOn (show (0:ℝ)∈Set.Icc (G m (1/2)) (G m 1) from
      ⟨by unfold G; linarith,by unfold G; norm_num⟩)
  have hl : 1/2<y := hy.1.lt_of_ne (by intro e; rw [← e] at he; unfold G at he; linarith)
  have hu : y<1 := hy.2.lt_of_ne (by intro e; rw [e] at he; unfold G at he; norm_num at he)
  refine ⟨y,hl,hu,he,?_,?_⟩
  · intro x hx hx'
    exact tang m x y (by linarith) (by linarith) hx' (by linarith) hu (by rw [he];simp)
  · intro z hz he'
    have mono (a b : ℝ) (ha : 1/2<a) (h : a<b) : G m a < G m b := by
      have u : 4*a^2*(1+a)<4*b^2*(1+b) := by
        exact mul_lt_mul_of_pos_of_nonneg' (by nlinarith) (by linarith) (by linarith) (by positivity)
      have v : (1-b)^3 ≤ (1-a)^3 := by
        have h1 := mul_nonneg (sub_nonneg.mpr h.le)
          (add_nonneg (sq_nonneg (2-a-b)) (add_nonneg (sq_nonneg (1-a)) (sq_nonneg (1-b))))
        linarith
      unfold G
      linarith [mul_le_mul_of_nonneg_left v (by linarith : 0≤m)]
    rcases lt_trichotomy z y with h|h|h
    · linarith [mono z y hz h]
    · exact h
    · linarith [mono y z hl h]


noncomputable def cost (m : ℕ) (a b : ℝ) (u : ℕ → ℝ) :=
  (a+b+∑ i ∈ range m,u i)^2*(1/(b^2+∑ i ∈ range m,u i^2) + 1/(a^2+∑ i ∈ range m,u i^2)
    + ∑ i ∈ range m,1/(a^2+b^2+(∑ j ∈ range m,u j^2)-u i^2))

theorem reduce (m : ℕ) (a b : ℝ) (u : ℕ → ℝ) (hb : 0<b) (ha : b≤a)
    (hu : ∀ i ∈ range m,0≤u i ∧ u i≤b) :
    ∃ x, 1/2≤x ∧ x<1 ∧ F m x ≤ cost m a b u := by
  let S := ∑ i ∈ range m,u i
  let T := ∑ i ∈ range m,u i^2
  have hs : 0 ≤ S := sum_nonneg (fun i hi => (hu i hi).1)
  have ht : 0 ≤ T := sum_nonneg (fun i _ => sq_nonneg _)
  have hl : T ≤ b*S := by
    unfold S T
    rw [mul_sum]
    exact sum_le_sum (fun i hi => by nlinarith [(hu i hi).1,(hu i hi).2])
  let A := a+S/2
  let B := b+S/2
  have ha' := hb.trans_le ha
  have hp : 0<A := by unfold A; positivity
  have hq : 0<B := by unfold B; positivity
  have e : a+b+S=A+B := by unfold A B; ring
  have ua : a^2+T ≤ A^2 := by unfold A; nlinarith
  have ub : b^2+T ≤ B^2 := by unfold B; nlinarith
  let x := (A^2+B^2)/(A+B)^2
  have xu : x<1 := (div_lt_one (by positivity : 0<(A+B)^2)).mpr (by nlinarith)
  refine ⟨x,(le_div_iff₀ (by positivity : 0<(A+B)^2)).mpr (by nlinarith [sq_nonneg (A-B)]),xu,?_⟩
  have eq : F m x = (A+B)^2*(1/B^2+1/A^2+(m:ℝ)/(A^2+B^2)) := by
    have d : 1-x = 2*A*B/(A+B)^2 := by unfold x; field_simp; ring
    unfold F
    rw [d]
    unfold x
    field_simp
    ring
  rw [eq]
  unfold cost
  change _ ≤ (a+b+S)^2*(1/(b^2+T)+1/(a^2+T)+∑ i ∈ range m,1/(a^2+b^2+T-u i^2))
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine add_le_add (add_le_add (one_div_le_one_div_of_le (by positivity) ub)
    (one_div_le_one_div_of_le (by positivity) ua)) ?_
  rw [show (m:ℝ)/(A^2+B^2)=∑ _i ∈ range m,1/(A^2+B^2) by simp [div_eq_mul_inv]]
  apply sum_le_sum
  intro i hi
  have ui : u i^2 ≤ T := single_le_sum (f := fun j => u j^2) (fun j _ => sq_nonneg _) hi
  exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith [sq_nonneg (u i)])
theorem attain (m : ℕ) (x : ℝ) (hx : 1/2≤x) (hx' : x<1) :
    ∃ a b : ℝ, 0<b ∧ b≤a ∧ F m x = cost m a b (fun _ => 0) := by
  let s := Real.sqrt (2*x-1)
  have hp : 0≤s := Real.sqrt_nonneg _
  have hs : s^2=2*x-1 := Real.sq_sqrt (by linarith)
  let a := (1+s)/2
  let b := (1-s)/2
  have ha : 0<a := by unfold a; positivity
  have hb : 0<b := by unfold b; nlinarith
  refine ⟨a,b,hb,by unfold a b;linarith,?_⟩
  have h : a+b=1 := by unfold a b;ring
  have e : x = a^2+b^2 := by unfold a b; nlinarith
  have d : 1-x=2*a*b := by nlinarith
  unfold F cost
  rw [d,e]
  simp [h]
  field_simp
  ring
end Note118
end VolOneA

#print axioms VolOneA.Note118.tang
#print axioms VolOneA.Note118.small
#print axioms VolOneA.Note118.large
#print axioms VolOneA.Note118.reduce
#print axioms VolOneA.Note118.attain
