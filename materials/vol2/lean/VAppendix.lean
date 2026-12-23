import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 10000000
namespace VAppendix
private theorem fourPos (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (a b c d e : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (he : 0≤e) :
    0 ≤ a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+e*y^4 := by positivity
private theorem nine (M : ℝ) (l : 1≤M) (h : M<9) :
    M*((9-M)/8)^3 ≤ 2 ∧
      M^2+8*((9-M)/8)^2 ≤ 1/M^2+8*(1/((9-M)/8)^2) := by
  have p : 0<M := by linarith
  have q : 0<9-M := by linarith
  have t : 0≤1024-M*(9-M)^3 ∧ 0≤ -M^4+18*M^3-89*M^2+128*M+72 := by
    rcases le_total M 4 with z|z
    · have w := fourPos (M-1) (4-M) (by linarith) (by linarith)
      constructor
      · linarith only [w 524 1571 1704 1088 512 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      · linarith only [w 56 152 399 512 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    · have w := fourPos (M-4) (9-M) (by linarith) q.le
      constructor
      · linarith only [w 1024 4096 6144 2971 524 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      · linarith only [w 576 2384 1471 344 56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  constructor
  · linarith only [t.1]
  · field_simp
    all_goals try rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (sq_nonneg (M-1)) t.2]

private theorem tangent (x m : ℝ) (hx : 0<x) (hm : 0<m) (h : x*m^3≤2) :
    1/m^2-m^2-(2/m^3+2*m)*(x-m) ≤ 1/x^2-x^2 := by
  have p : 0≤(x-m)^2*(m+x*(2-x*m^3)) :=
    mul_nonneg (sq_nonneg _) (add_nonneg hm.le (mul_nonneg hx.le (sub_nonneg.mpr h)))
  field_simp
  all_goals try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg p (sq_nonneg m)]

theorem ex847_general (n : ℕ) (hn : 2≤n) (h9 : n≤9)
    (x : ℕ → ℝ) (hx : ∀ i,0<x i) (h : ∑ i ∈ range n,x i=(n:ℝ)) :
    (∑ i ∈ range n,x i^2) ≤ ∑ i ∈ range n,1/(x i)^2 := by
  obtain ⟨j,hj,mj⟩ := exists_max_image (range n) x (nonempty_range_iff.mpr (by omega))
  let M := x j
  let s := (range n).erase j
  have ns : s.card+1=n := by unfold s; rw [card_erase_add_one hj,card_range]
  have r : (s.card:ℝ)+1=n := by exact_mod_cast ns
  have k : (n:ℝ) ≤ 9 := by exact_mod_cast h9
  have e : M+(∑ i ∈ s,x i)=n := (add_sum_erase _ x hj).trans h
  have q : M<9 := by
    linarith only [e,k,sum_pos (s:=s) (fun i _ => hx i) (card_pos.mp (by omega))]
  have l : 1≤M := by
    have y := sum_le_sum (s:=range n) (fun i hi => mj i hi)
    rw [sum_const,card_range,nsmul_eq_mul,h] at y
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by exact_mod_cast (show 0<n by omega))
    rw [mul_one]
    exact y
  let m := (9-M)/8
  have hm : 0<m := by unfold m; linarith
  obtain ⟨g,w⟩ := nine M l q
  have p (i : ℕ) (hi : i∈s) : x i*m^3 ≤ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (mj i (mem_of_mem_erase hi)) (by positivity)) g
  let u := 1/m^2-m^2
  let v := 2/m^3+2*m
  have z : u-v*(1-m)≤0 := by
    have a := tangent 1 m one_pos hm ((mul_le_mul_of_nonneg_right l (pow_nonneg hm.le 3)).trans g)
    unfold u v
    linarith only [a]
  have y := sum_le_sum (s:=s) (fun i hi => tangent _ _ (hx i) hm (p i hi))
  change (∑ i ∈ s,(u-v*(x i-m))) ≤ ∑ i ∈ s,(1/x i^2-x i^2) at y
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,sum_sub_distrib,sum_const,
    nsmul_eq_mul,sum_sub_distrib] at y
  have b : 8*m=9-M := by unfold m; ring
  have c : 8*u ≤ (∑ i ∈ s,1/x i^2)-(∑ i ∈ s,x i^2) := by
    have jz := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr k) z
    linear_combination y+jz+v*e-v*b-(u+v*m)*r
  rw [← add_sum_erase _ (fun i => x i^2) hj,← add_sum_erase _ (fun i => 1/x i^2) hj]
  change M^2+(∑ i ∈ s,x i^2) ≤ 1/M^2+(∑ i ∈ s,1/x i^2)
  unfold u m at c
  linarith only [c,w]

theorem ex847 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : a+b+c+d=4) : a^2+b^2+c^2+d^2 ≤ 1/a^2+1/b^2+1/c^2+1/d^2 := by
  let x := fun i : ℕ => if i=0 then a else if i=1 then b else if i=2 then c else d
  have p (i : ℕ) : 0<x i := by unfold x; split_ifs <;> assumption
  have g := ex847_general 4 (by decide) (by decide) x p (by norm_num [x,sum_range_succ]; exact h)
  norm_num [x,sum_range_succ] at g
  simpa only [one_div] using g


end VAppendix

#print axioms VAppendix.ex847_general
#print axioms VAppendix.ex847
