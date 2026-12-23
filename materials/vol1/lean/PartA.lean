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

theorem ex311 {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hs : ∑ i, a i = (n : ℝ)) :
    ∑ i, a i ^ n ≤ ∑ i, a i ^ (n+1) := by
  have h : ∑ i, (a i - 1) ≤ ∑ i, (a i ^ (n+1) - a i ^ n) := by
    apply sum_le_sum
    intro i _
    rw [pow_succ]
    rcases le_total (a i) 1 with u | u
    · nlinarith [pow_le_one₀ (ha i).le u (n := n)]
    · nlinarith [one_le_pow₀ u (n := n)]
  simp [sum_sub_distrib, hs] at h
  linarith

theorem ex312 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hs : a^2+b^2+c^2+d^2=4) :
    4/3 ≤ a^2/(b+c+d)+b^2/(c+d+a)+c^2/(d+a+b)+d^2/(a+b+c) := by
  have aux (x y : ℝ) (hx : 0<x) (hy : 0<y) :
      x^2*(6-y) ≤ 9*(x^2/y) := by
    rw [← mul_div_assoc, le_div_iff₀ hy]
    nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (y-3))]
  have cub (x : ℝ) (hx : 0<x) : 0 ≤ (x-1)^2*(x+1) := by positivity
  have t : a+b+c+d ≤ 4 := by
    nlinarith [sq_nonneg (a-1),sq_nonneg (b-1),sq_nonneg (c-1),sq_nonneg (d-1)]
  linarith only [aux a (b+c+d) ha (by positivity),aux b (c+d+a) hb (by positivity),
    aux c (d+a+b) hc (by positivity),aux d (a+b+c) hd (by positivity),
    cub a ha,cub b hb,cub c hc,cub d hd, t,hs,congrArg (fun x : ℝ => x*(a+b+c+d)) hs]

theorem ex313 (a b c : ℝ) (ha : 1<a) (hb : 1<b) (hc : 1<c)
    (hs : 1/(a^2-1)+1/(b^2-1)+1/(c^2-1)=1) :
    1/(a+1)+1/(b+1)+1/(c+1) ≤ 1 := by
  have aux (x : ℝ) (hx : 1<x) : 4*(1/(x+1)) ≤ 1/(x^2-1)+1 := by
    have hh : 0<x^2-1 := by nlinarith
    have hu : 0<x := by linarith
    field_simp
    rw [div_le_div_iff₀ (by positivity) hh]
    nlinarith [mul_nonneg (sq_nonneg (x-2)) (show 0 ≤ x+1 by linarith)]
  linarith [aux a ha, aux b hb, aux c hc]

theorem ex314 (a b c d e : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (he : 0≤e)
    (hs : 1/(4+a)+1/(4+b)+1/(4+c)+1/(4+d)+1/(4+e)=1) :
    a/(4+a^2)+b/(4+b^2)+c/(4+c^2)+d/(4+d^2)+e/(4+e^2) ≤ 1 := by
  have aux (x : ℝ) (hx : 0≤x) : x/(4+x^2) ≤ 4/5 - 3*(1/(4+x)) := by
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+1 by linarith)]
  linarith [aux a ha, aux b hb, aux c hc, aux d hd, aux e he]

theorem ex315 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hs : a+b+c+d=4) :
    1/(11+a^2)+1/(11+b^2)+1/(11+c^2)+1/(11+d^2) ≤ 1/3 := by
  have aux (x : ℝ) (hx : x≤4) : 1/(11+x^2) ≤ (7-x)/72 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ 5-x by linarith)]
  linarith [aux a (by linarith),aux b (by linarith),aux c (by linarith),aux d (by linarith)]

theorem ex316 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hs : a+b+c=3) :
    a^2+b^2+c^2 ≤ 1/a^2+1/b^2+1/c^2 := by
  have aux (x : ℝ) (hx : 0<x) (h : x≤7/3) : x^2+4*(1-x) ≤ 1/x^2 := by
    have hp : 0 ≤ 1+2*x-x^2 := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (x-1)) hp]
  have sm (x : ℝ) (hx : 0<x) (h : x≤1/3) : 9 ≤ 1/x^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have ht : a^2+b^2+c^2 ≤ 9 := by nlinarith [congrArg (fun x : ℝ => x^2) hs]
  by_cases hh : a≤1/3 ∨ b≤1/3 ∨ c≤1/3
  · have h₁ : 0 < 1/a^2 := by positivity
    have h₂ : 0 < 1/b^2 := by positivity
    have h₃ : 0 < 1/c^2 := by positivity
    rcases hh with h|h|h
    · linarith [sm a ha h]
    · linarith [sm b hb h]
    · linarith [sm c hc h]
  simp only [not_or,not_le] at hh
  linarith [aux a ha (by linarith),aux b hb (by linarith),aux c hc (by linarith)]



theorem ex321 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hs : a+b+c+d=1/a+1/b+1/c+1/d) :
    Real.sqrt (a^2+3)+Real.sqrt (b^2+3)+Real.sqrt (c^2+3)+Real.sqrt (d^2+3) ≤ 2*(a+b+c+d) := by
  have aux (x : ℝ) (hx : 0<x) : Real.sqrt (x^2+3) ≤ (5*x+3*(1/x))/4 := by
    have hh : (4*x*Real.sqrt (x^2+3))^2 ≤ (5*x^2+3)^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (x^2-1)]
    have ht := le_of_sq_le_sq hh (show 0 ≤ 5*x^2+3 by positivity)
    apply le_of_mul_le_mul_left _ hx
    rw [mul_div_assoc',mul_add,← mul_assoc x 3, mul_comm x 3,mul_assoc 3,mul_one_div,div_self hx.ne']
    linarith
  linarith [aux a ha, aux b hb, aux c hc, aux d hd]

theorem ex322 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hs : a+b+c=3) :
    1/(c^2+a+b)+1/(a^2+b+c)+1/(b^2+c+a) ≤ 1 := by
  have aux (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) (h : x+y+z=3) :
      1/(x^2+y+z) ≤ (4-x)/9 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ 3-x by linarith)]
  linarith [aux a b c ha hb hc hs, aux b c a hb hc ha (by linarith), aux c a b hc ha hb (by linarith)]

theorem ex325 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hs : a^2+b^2+c^2+d^2=4) :
    1/(5-a)+1/(5-b)+1/(5-c)+1/(5-d) ≤ 1 := by
  have aux (x : ℝ) (hx : x^2 ≤ 4) : 1/(5-x) ≤ (7+x^2)/32 := by
    rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ 3-x by nlinarith)]
  linarith [aux a (by nlinarith),aux b (by nlinarith),aux c (by nlinarith),aux d (by nlinarith)]


private theorem triAux (p q r x y z : ℝ) (hs : p+q+r=0)
    (h₁ : 0 ≤ (p-q)*(x-y)) (h₂ : 0 ≤ (q-r)*(y-z)) (h₃ : 0 ≤ (r-p)*(z-x)) :
    0 ≤ p*x+q*y+r*z := by
  have ht : (p+q+r)*(x+y+z)=0 := by rw [hs,zero_mul]
  linarith

private def A (x y z : ℝ) := (x^2-y*z)*(y+z)
private theorem triOrder (D : ℝ → ℝ → ℝ → ℝ)
    (hp : ∀ x y z, 0<x → 0<y → 0<z → 0<D x y z)
    (hd : ∀ x y z, 0<x → 0<y → 0<z → y≤x → D x y z ≤ D y z x)
    (hs : ∀ x y z, D x y z = D x z y)
    (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    0 ≤ A a b c * (1/D a b c) + A b c a * (1/D b c a) + A c a b * (1/D c a b) := by
  have ord (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) (h : y≤x) :
      0 ≤ (A x y z-A y z x)*(1/D x y z-1/D y z x) := by
    apply mul_nonneg
    · unfold A
      linarith only [mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ x*y+2*z*(x+y)+z^2 by positivity)]
    · exact sub_nonneg.mpr (one_div_le_one_div_of_le (hp x y z hx hy hz) (hd x y z hx hy hz h))
  have both (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
      0 ≤ (A x y z-A y z x)*(1/D x y z-1/D y z x) := by
    rcases le_total y x with h|h
    · exact ord x y z hx hy hz h
    · have u := ord y x z hy hx hz h
      rw [hs y x z,hs x z y] at u
      unfold A at *
      linarith only [u]
  exact triAux _ _ _ _ _ _ (by unfold A; ring) (both a b c ha hb hc)
    (both b c a hb hc ha) (both c a b hc ha hb)

theorem ex323 (a b c k : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hk : 0≤k) (hk' : k<2) :
    0 ≤ (a^2-b*c)/(b^2+c^2+k*a^2)+(b^2-c*a)/(c^2+a^2+k*b^2)+(c^2-a*b)/(a^2+b^2+k*c^2) := by
  let D := fun x y z : ℝ => (y+z)*(y^2+z^2+k*x^2)
  have hp (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) : 0<D x y z := by unfold D; positivity
  have hd (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) (h : y≤x) : D x y z ≤ D y z x := by
    have g : 0 ≤ x^2+y^2+z^2-(k-1)*(x*y+y*z+z*x) := by
      linarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x),
        mul_nonneg (sub_nonneg.mpr hk'.le) (show 0 ≤ x*y+y*z+z*x by positivity)]
    unfold D
    linarith only [mul_nonneg (sub_nonneg.mpr h) g]
  have h := triOrder D hp hd (by intros; unfold D; ring) a b c ha hb hc
  have e (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
      A x y z*(1/D x y z)=(x^2-y*z)/(y^2+z^2+k*x^2) := by
    unfold A D
    field_simp
    ring
  rwa [e a b c ha hb hc,e b c a hb hc ha,e c a b hc ha hb] at h

theorem ex324 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    Real.sqrt (a^2+8*b*c)+Real.sqrt (b^2+8*c*a)+Real.sqrt (c^2+8*a*b) ≤ 3*(a+b+c) := by
  let D := fun x y z : ℝ => (y+z)*(3*x+Real.sqrt (x^2+8*y*z))
  have hp (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) : 0<D x y z := by unfold D; positivity
  have hd (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) (h : y≤x) : D x y z ≤ D y z x := by
    let u := Real.sqrt (x^2+8*y*z)
    let v := Real.sqrt (y^2+8*z*x)
    have hu : u^2=x^2+8*y*z := Real.sq_sqrt (by positivity)
    have hv : v^2=y^2+8*z*x := Real.sq_sqrt (by positivity)
    have g : 0 ≤ 8*x^2+8*y^2+8*z^2+15*z*(x+y)+6*x*y-3*((y+z)*u+(z+x)*v) := by
      nlinarith [sq_nonneg (y+z-u),sq_nonneg (z+x-v)]
    have hf : 0 < (y+z)*u+(z+x)*v := by unfold u v; positivity
    apply le_of_mul_le_mul_right _ hf
    change (y+z)*(3*x+u)*_ ≤ (z+x)*(3*y+v)*_
    have hu' := congrArg (fun t : ℝ => (y+z)^2*t) hu
    have hv' := congrArg (fun t : ℝ => (z+x)^2*t) hv
    have h0 := mul_nonneg (mul_nonneg hz.le (sub_nonneg.mpr h)) g
    dsimp only at hu' hv'
    linear_combination h0 + hu' - hv'
  have h := triOrder D hp hd (by intros; unfold D; ring_nf) a b c ha hb hc
  have e (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
      A x y z*(1/D x y z)=(3*x-Real.sqrt (x^2+8*y*z))/8 := by
    unfold A D
    field_simp
    nlinarith [Real.sq_sqrt (show 0 ≤ x^2+8*y*z by positivity)]
  rw [e a b c ha hb hc,e b c a hb hc ha,e c a b hc ha hb] at h
  linarith

theorem ex328 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hs : a^4+b^4+c^4=3) :
    1/(4-a*b)+1/(4-b*c)+1/(4-c*a) ≤ 1 := by
  have aux (x y z : ℝ) (h : x^4+y^4+z^4=3) : 1/(4-x*y) ≤ (5+(x*y)^2)/18 := by
    have hu : x*y ≤ 2 := by nlinarith [sq_nonneg (x^2-y^2),sq_nonneg (z^2),sq_nonneg (x*y-1)]
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (x*y-1)) (show 0 ≤ 2-x*y by linarith)]
  linarith [aux a b c hs, aux b c a (by linarith),aux c a b (by linarith),
    sq_nonneg (a^2-b^2),sq_nonneg (b^2-c^2),sq_nonneg (c^2-a^2)]



private theorem schur3 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    0 ≤ a^3+b^3+c^3+3*a*b*c - (a*b*(a+b)+b*c*(b+c)+c*a*(c+a)) := by
  have aux (x y z : ℝ) (hx : 0≤x) (h : x≤y) (j : x≤z) :
      0 ≤ x^3+y^3+z^3+3*x*y*z - (x*y*(x+y)+y*z*(y+z)+z*x*(z+x)) := by
    linarith only [mul_nonneg (mul_nonneg hx (sub_nonneg.mpr h)) (sub_nonneg.mpr j),
      mul_nonneg (sq_nonneg (y-z)) (show 0 ≤ y+z-x by linarith)]
  rcases le_total a b with h|h
  · rcases le_total a c with j|j
    · exact aux a b c ha h j
    · linarith only [aux c a b hc j (j.trans h)]
  · rcases le_total b c with j|j
    · linarith only [aux b c a hb j h]
    · linarith only [aux c a b hc (j.trans h) j]

theorem ex327 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hs : a+b+c=3) :
    1/(9-a*b)+1/(9-b*c)+1/(9-c*a) ≤ 3/8 := by
  have aux (x : ℝ) (hx : x≤3) :
      384*(1/(9-x)) ≤ 48+6*(x-1)+(x-1)^2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    linarith only [mul_nonneg (sq_nonneg (x-1)) (sub_nonneg.mpr hx)]
  let s := a*b+b*c+c*a
  have h₁ : s ≤ 3 := by
    unfold s
    nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a),congrArg (fun x : ℝ => x^2) hs]
  have h₂ : 9+3*a*b*c ≥ 4*s := by
    have g : 0 ≤ (a+b+c)^3+9*a*b*c-4*(a+b+c)*s := by
      unfold s
      linarith only [schur3 a b c ha.le hb.le hc.le]
    rw [hs] at g
    linarith
  have h₃ : s^2+4*s ≤ 15+6*a*b*c := by
    rcases le_total s 1 with h|h
    · have hh : 0 ≤ s := by unfold s; positivity
      nlinarith [show 0 ≤ a*b*c by positivity]
    · nlinarith
  have h₄ : (a*b)^2+(b*c)^2+(c*a)^2=s^2-6*a*b*c := by
    calc
      _ = s^2-2*(a+b+c)*a*b*c := by unfold s; ring
      _ = _ := by rw [hs]; ring
  unfold s at *
  linarith [aux (a*b) (by nlinarith), aux (b*c) (by nlinarith), aux (c*a) (by nlinarith)]

#print axioms VolOneA.ex311
#print axioms VolOneA.ex312
#print axioms VolOneA.ex313
#print axioms VolOneA.ex314
#print axioms VolOneA.ex315
#print axioms VolOneA.ex316
#print axioms VolOneA.ex321
#print axioms VolOneA.ex322
#print axioms VolOneA.ex325
#print axioms VolOneA.ex323
#print axioms VolOneA.ex324
#print axioms VolOneA.ex328
#print axioms VolOneA.ex327
