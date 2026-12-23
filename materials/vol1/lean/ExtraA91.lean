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

private theorem cubeC (x y : ℝ) (h : x^3 ≤ y^3) : x ≤ y := by
  by_contra n
  have p := lt_of_not_ge n
  have t : 0 < x^2+x*y+y^2 := by linarith only [sq_pos_of_pos (sub_pos.mpr p),sq_nonneg (x+y)]
  linarith only [mul_pos (sub_pos.mpr p) t,h]

noncomputable def cubeRootC (x : ℝ) : ℝ :=
    if 0 ≤ x then x^((↑(3:ℕ) : ℝ)⁻¹) else -((-x)^((↑(3:ℕ) : ℝ)⁻¹))

private theorem rootC (x : ℝ) : (cubeRootC x)^3=x := by
  unfold cubeRootC
  split_ifs with h
  · exact Real.rpow_inv_natCast_pow h (by norm_num)
  rw [show ∀ x : ℝ, (-x)^3 = -(x^3) from fun x => by ring, Real.rpow_inv_natCast_pow (by linarith) (by norm_num)]
  ring

theorem p144_note (a b c : ℝ) :
    let k := (1+Real.sqrt 513)/16
   
    0 ≤ cubeRootC (k*a^2-b*c)+cubeRootC (k*b^2-c*a)+cubeRootC (k*c^2-a*b) := by
  intro k
  have h : 1 < k := by
    have e := Real.sq_sqrt (show (0:ℝ)≤513 by norm_num)
    have u := Real.sqrt_nonneg 513
    unfold k
    nlinarith
  have he : k*(8*k-1)=16 := by
    unfold k
    linarith only [Real.sq_sqrt (show (0:ℝ)≤513 by norm_num)]
  let x := cubeRootC (k*a^2-b*c)
  let y := cubeRootC (k*b^2-c*a)
  let z := cubeRootC (k*c^2-a*b)
  have hx : x^3=k*a^2-b*c := rootC _
  have hy : y^3=k*b^2-c*a := rootC _
  have hz : z^3=k*c^2-a*b := rootC _
  have s : 0 ≤ x^3+y^3+z^3 := by
    linarith only [hx,hy,hz,sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a),
      mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ a^2+b^2+c^2 by positivity)]
  have f (u v w : ℝ) : 0 ≤ k*u^2-v*w+4*(k*v^2-w*u+k*w^2-u*v) := by
    apply le_of_mul_le_mul_left _ (show 0 < k by linarith)
    have t : 0 ≤ (4+k/2)*(v-w)^2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith only [t,sq_nonneg (k*u-2*(v+w)),congrArg (fun r : ℝ => r*(v^2+w^2)) he]
  have aux (i j k : ℝ) (p : 0 ≤ i^3+j^3+k^3) (q : 0 ≤ i^3+4*(j^3+k^3))
      (u : 0 ≤ j*k) : 0 ≤ i+j+k := by
    suffices -(j+k) ≤ i by linarith
    apply cubeC
    rcases le_total 0 (j+k) with l|l
    · linarith only [mul_nonneg u l,p]
    · linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (j-k)) l,q]
  change 0 ≤ x+y+z
  have r : 0 ≤ y*z ∨ 0 ≤ z*x ∨ 0 ≤ x*y := by
    rcases le_total 0 x with i|i <;> rcases le_total 0 y with j|j <;> rcases le_total 0 z with k|k
    all_goals first | exact Or.inl (mul_nonneg j k) | exact Or.inr (Or.inl (mul_nonneg k i))
                    | exact Or.inr (Or.inr (mul_nonneg i j)) | exact Or.inl (mul_nonneg_of_nonpos_of_nonpos j k)
                    | exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos k i))
                    | exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos i j))
  rcases r with p|p|p
  · exact aux x y z s (by linarith only [hx,hy,hz,f a b c]) p
  · linarith only [aux y z x (by linarith only [s]) (by linarith only [hx,hy,hz,f b c a]) p]
  · linarith only [aux z x y (by linarith only [s]) (by linarith only [hx,hy,hz,f c a b]) p]


private theorem g146 (x : ℝ) (h : 1 ≤ 5*x) :
    0 ≤ 32*x^5+32*x^4-16*x^3-16*x^2+9*x-1 := by
  rcases le_total 2 (5*x) with i|i
  · obtain ⟨r,hr,e⟩ := exists_nonneg_add_of_le (show 2/5 ≤ x by linarith)
    rw [← e]; ring_nf; positivity
  have p (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
      0 ≤ 32*(2*u+v)^5+32*(2*u+v)^4*(5*(u+v))-16*(2*u+v)^3*(5*(u+v))^2-
      16*(2*u+v)^2*(5*(u+v))^3+9*(2*u+v)*(5*(u+v))^4-(5*(u+v))^5 := by
    ring_nf
    positivity
  have f := p (5*x-1) (2-5*x) (by linarith) (by linarith)
  linarith only [f]

theorem p146_note (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hs : a^2+b^2+c^2=3) :
    5*min a (min b c) ≤ 1+4*a*b*c := by
  have aux (x y z : ℝ) (p : 0≤x) (q : x≤y) (r : x≤z) (s : x^2+y^2+z^2=3) :
      5*x ≤ 1+4*x*y*z := by
    have e : x≤1 := by nlinarith
    have v := p.trans q
    have w := p.trans r
    rcases le_total (5*x) 1 with h|h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    rw [← sub_le_iff_le_add']
    apply le_of_sq_le_sq _ (by positivity)
    have g := mul_nonneg (sub_nonneg.mpr e) (g146 x h)
    have l := mul_nonneg (sq_nonneg x) (mul_nonneg (show 0 ≤ y^2-x^2 by nlinarith) (show 0 ≤ z^2-x^2 by nlinarith))
    linarith only [g,l,congrArg (fun t : ℝ => x^4*t) s]
  rcases le_total a (min b c) with h|h
  · rw [min_eq_left h]
    exact aux a b c ha (le_min_iff.mp h).1 (le_min_iff.mp h).2 hs
  rw [min_eq_right h]
  rcases le_total b c with i|i
  · rw [min_eq_left i] at *
    linarith only [aux b a c hb h i (by linarith)]
  · rw [min_eq_right i] at *
    linarith only [aux c a b hc h i (by linarith)]

#print axioms VolOneA.p144_note
#print axioms VolOneA.p146_note
