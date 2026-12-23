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

private theorem pair119 (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    24/(a+b)^3 ≤ 1/a^3+1/b^3+2/(a^3+b^3) := by
  have aux (x y : ℝ) (q : 0 ≤ y) (p : y≤x) :
      24*x^3*y^3*(x^3+y^3) ≤ (x+y)^3*((x^3+y^3)^2+2*x^3*y^3) := by
    obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le p
    rw [← sub_nonneg]
    ring_nf
    positivity
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rcases le_total a b with h|h
  · linarith only [aux b a ha.le h]
  · linarith only [aux a b hb.le h]

private theorem tri119 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    243/(2*(a+b+c)^3) ≤ 1/a^3+1/b^3+1/c^3+1/(a^3+b^3)+1/(b^3+c^3)+1/(c^3+a^3) := by
  let t := 2*(a+b+c)/3
  have ht : 0<t := by unfold t;positivity
  have aux (x : ℝ) (hx : 0<x) : 4/t^3-3*x/t^4 ≤ 1/x^3 := by
    rw [show 4/t^3-3*x/t^4=(4*t-3*x)/t^4 by field_simp;ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show 0≤(t-x)^2*(t^2+2*t*x+3*x^2) by positivity]
  have h : 3/t^3 ≤ 1/(a+b)^3+1/(b+c)^3+1/(c+a)^3 := by
    have e : 3*(a+b)/t^4+3*(b+c)/t^4+3*(c+a)/t^4=9/t^3 := by
      field_simp
      unfold t
      ring
    linear_combination aux (a+b) (by positivity)+aux (b+c) (by positivity)+aux (c+a) (by positivity)+e
  rw [show 243/(2*(a+b+c)^3)=12*(3/t^3) by unfold t; field_simp; ring]
  linear_combination 12*h+(pair119 a b ha hb+pair119 b c hb hc+pair119 c a hc ha)/2

private theorem low119 (a b c d : ℝ) (hd : 0<d) (p : d≤a) (q : d≤b) (r : d≤c) :
    243/(2*(a+b+c+d)^3) ≤
      1/(a^3+d^3)+1/(b^3+d^3)+1/(c^3+d^3)+1/(a^3+b^3)+1/(b^3+c^3)+1/(c^3+a^3) := by
  have ha := hd.trans_le p
  have hb := hd.trans_le q
  have hc := hd.trans_le r
  have u (x : ℝ) (h : d≤x) : x^3+d^3 ≤ (x+d/3)^3 := by
    obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le h
    rw [← sub_nonneg];ring_nf;positivity
  have g := tri119 (a+d/3) (b+d/3) (c+d/3) (by positivity) (by positivity) (by positivity)
  rw [show a+d/3+(b+d/3)+(c+d/3)=a+b+c+d by ring] at g
  apply g.trans
  repeat' first | apply add_le_add | apply one_div_le_one_div_of_le (by positivity) | linarith only [u a p,u b q,u c r,pow_pos hd 3]

theorem p119_note (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    243/(2*(a+b+c+d)^3) ≤ 1/(a^3+b^3)+1/(a^3+c^3)+1/(a^3+d^3)+1/(b^3+c^3)+1/(b^3+d^3)+1/(c^3+d^3) := by
  have aux : (d≤a ∧ d≤b ∧ d≤c) ∨ (c≤a ∧ c≤b ∧ c≤d) ∨ (b≤a ∧ b≤c ∧ b≤d) ∨ (a≤b ∧ a≤c ∧ a≤d) := by
    rcases le_total a b with l|l
    · rcases le_total c d with k|k
      · rcases le_total a c with m|m
        · exact Or.inr (Or.inr (Or.inr ⟨l,m,m.trans k⟩))
        · exact Or.inr (Or.inl ⟨m,m.trans l,k⟩)
      · rcases le_total a d with m|m
        · exact Or.inr (Or.inr (Or.inr ⟨l,m.trans k,m⟩))
        · exact Or.inl ⟨m,m.trans l,k⟩
    · rcases le_total c d with k|k
      · rcases le_total b c with m|m
        · exact Or.inr (Or.inr (Or.inl ⟨l,m,m.trans k⟩))
        · exact Or.inr (Or.inl ⟨m.trans l,m,k⟩)
      · rcases le_total b d with m|m
        · exact Or.inr (Or.inr (Or.inl ⟨l,m.trans k,m⟩))
        · exact Or.inl ⟨m.trans l,m,k⟩
  rcases aux with ⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩
  · convert low119 a b c d hd i j k using 1; ring
  · convert low119 a b d c hc i j k using 1 <;> ring
  · convert low119 a c d b hb i j k using 1 <;> ring
  · convert low119 b c d a ha i j k using 1 <;> ring


end VolOneA

#print axioms VolOneA.p119_note
