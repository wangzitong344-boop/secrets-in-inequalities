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

theorem p1102_note (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    2 ≤ a/√(b^2-b*c+c^2)+b/√(c^2-c*a+a^2)+c/√(a^2-a*b+b^2) := by
  have aux (x y z : ℝ) (p : 0≤z) (h : 0<x+z) (k : 0<y+z) (u : z≤x) (v : z≤y) :
      2 ≤ x/√(y^2-y*z+z^2)+y/√(z^2-z*x+x^2)+z/√(x^2-x*y+y^2) := by
    have hx : 0<x := by linarith
    have hy : 0<y := by linarith
    have f : 0 < y^2-y*z+z^2 := by nlinarith [sq_nonneg (y-z)]
    have g : 0 < z^2-z*x+x^2 := by nlinarith [sq_nonneg (z-x)]
    have e : 2 ≤ x/y+y/x := by field_simp; try rw [le_div_iff₀ (by positivity)]
                                      <;> nlinarith [sq_nonneg (x-y)]
    refine le_trans e (le_trans (add_le_add ?_ ?_) (le_add_of_nonneg_right (by positivity)))
    · exact div_le_div_of_nonneg_left hx.le (sqrt_pos.mpr f) ((sqrt_le_iff).mpr ⟨hy.le,by nlinarith⟩)
    · exact div_le_div_of_nonneg_left hy.le (sqrt_pos.mpr g) ((sqrt_le_iff).mpr ⟨hx.le,by nlinarith⟩)
  rcases le_total c a with h|h
  · rcases le_total c b with i|i
    · exact aux a b c hc (by linarith) hbc h i
    · linarith only [aux c a b hb (by linarith) hab i (i.trans h)]
  · rcases le_total a b with i|i
    · linarith only [aux b c a ha (by linarith) hca i h]
    · linarith only [aux c a b hb (by linarith) hab (i.trans h) i]

theorem p127_note (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    (1+a)*(1+b)*(1+c) ≤ a^2+b^2+c^2+2*a*b*c+3 := by
  have aux (x y z : ℝ) (hz : 0≤z) (u : z≤x) (v : z≤y) :
      (1+x)*(1+y)*(1+z) ≤ x^2+y^2+z^2+2*x*y*z+3 := by
    by_cases h : z≤1
    · linarith only [show 0 ≤ (z+1)*(x+y-2)^2 by positivity, sq_nonneg (z-1),
        mul_nonneg (show 0 ≤ 3-z by linarith) (sq_nonneg (x-y))]
    obtain ⟨r,hr,rfl⟩ := exists_nonneg_add_of_le (le_of_not_ge h)
    obtain ⟨s,hs,rfl⟩ := exists_nonneg_add_of_le u
    obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le v
    rw [← sub_nonneg]
    ring_nf
    positivity
  rcases le_total c a with h|h
  · rcases le_total c b with i|i
    · exact aux a b c hc h i
    · linarith only [aux c a b hb i (i.trans h)]
  · rcases le_total a b with i|i
    · linarith only [aux b c a ha i h]
    · linarith only [aux c a b hb (i.trans h) i]

private theorem sch (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    4*(a+b+c)*(a*b+b*c+c*a) ≤ (a+b+c)^3+9*a*b*c := by
  have aux (x y z : ℝ) (p : 0≤z) (h : z≤y) (i : y≤x) :
      4*(x+y+z)*(x*y+y*z+z*x) ≤ (x+y+z)^3+9*x*y*z := by
    obtain ⟨r,hr,rfl⟩ := exists_nonneg_add_of_le h
    obtain ⟨s,hs,rfl⟩ := exists_nonneg_add_of_le i
    rw [← sub_nonneg];ring_nf;positivity
  rcases le_total c a with h|h
  · rcases le_total c b with i|i
    · rcases le_total b a with l|l
      · exact aux a b c hc i l
      · linarith only [aux b a c hc h l]
    · linarith only [aux a c b hb i h]
  · rcases le_total a b with i|i
    · rcases le_total b c with l|l
      · linarith only [aux c b a ha i l]
      · linarith only [aux b c a ha h l]
    · linarith only [aux c a b hb i h]

theorem p133_note (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a+b+c=2) :
    1 ≤ a/√(3+b^2+c^2)+b/√(3+c^2+a^2)+c/√(3+a^2+b^2) := by
  have aux (x y z : ℝ) (p : 0≤x) : x*(9-y^2-z^2) ≤ 16*(x/√(3+y^2+z^2)) := by
    let t := √(3+y^2+z^2)
    have ht : 0<t := by unfold t; positivity
    have e : t^2=3+y^2+z^2 := sq_sqrt (by positivity)
    rw [← mul_div_assoc,le_div_iff₀ ht]
    linarith only [show 0 ≤ x*(t-2)^2*(t+4) by positivity,congrArg (fun k => x*t*k) e]
  have s := sch a b c ha hb hc
  rw [h] at s
  linarith only [aux a b c ha,aux b c a hb,aux c a b hc,s,h,show 0 ≤ a*b*c by positivity,
    congrArg (fun t => t*(a*b+b*c+c*a)) h]

theorem p122_2_note (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a*b+b*c+c*a=1) :
    3 ≤ 1/(a+b)+1/(b+c)+1/(c+a)+1/(a+b+c) := by
  have p : 0<a+b := by by_contra! r; rw [show a=0 by linarith,show b=0 by linarith] at h;linarith
  have q : 0<b+c := by by_contra! r; rw [show b=0 by linarith,show c=0 by linarith] at h;linarith
  have r : 0<c+a := by by_contra! l; rw [show c=0 by linarith,show a=0 by linarith] at h;linarith
  let S := a+b+c
  have hs : 1≤S := by unfold S;nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  have e : 0 ≤ S*(S-1)*(S-2)+(3*S-1)*(a*b*c) := by
    rcases le_total 2 S with i|i
    · exact add_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
        (mul_nonneg (by linarith) (by positivity))
    have g := sch a b c ha hb hc
    rw [h] at g
    change 4*S*1 ≤ S^3+9*a*b*c at g
    linarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ 3*S-1 by linarith),
      mul_nonneg (show 0 ≤ S*(2-S) by nlinarith) (show 0 ≤ 3*S^2-4*S+7 by nlinarith)]
  have u : 0<a+b+c := by linarith
  field_simp
  try rw [le_div_iff₀ (by positivity)]
  unfold S at e
  linarith only [e,congrArg (fun t => t*((a+b+c)*(2-3*(a+b+c)))) h]

#print axioms VolOneA.p1102_note
#print axioms VolOneA.p127_note
#print axioms VolOneA.p133_note
#print axioms VolOneA.p122_2_note
