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
namespace V2AE
private noncomputable def L (x y z : ℝ) :=
  ((x^2-1)^2+(2*x+y)^2)*((x^2-1)^2+(2*x+x^2*z)^2) - x^2*(2*x^2+x*y+2+x*z)^2
private noncomputable def R (x y z : ℝ) :=
  6*x^3*(2*x^2+x*y+2+x*z-4*x)
private theorem first (x y z : ℝ) (hx : 1≤x) (hy : 0≤y) (hz : 0≤z) :
    4*x^2*(2*x+y+2*x^3+x^4*z-4*x^2) ≤ L x y z := by
  obtain ⟨t,ht,e⟩ : ∃ t : ℝ, 0≤t ∧ x=1+t := ⟨x-1,by linarith,by ring⟩
  rw [e]
  unfold L
  apply sub_nonneg.mp
  ring_nf
  positivity
private theorem second (x y z : ℝ) (hx : 1≤x) (hy : 0≤y) (hz : 0≤z) :
    R x y z ≤ L x y z := by
  have h0 : 0<x := by linarith
  have l : 0 ≤ L x y z - R x y z - ((2*x^2+1)*y^2 + 2*x*(-3*x^3+2*x^2+2)*y
      + (x-1)^2*(x^6+2*x^5+3*x^4-8*x^3+3*x^2+2*x+1)) := by
    obtain ⟨t,ht,e⟩ : ∃ t : ℝ, 0≤t ∧ x=1+t := ⟨x-1,by linarith,by ring⟩
    rw [e]
    unfold L R
    ring_nf
    positivity
  rcases le_total x (9/8) with g|g
  · have b : 0≤ -3*x^3+2*x^2+2 := by
      have k := mul_nonneg (sub_nonneg.mpr g) (sq_nonneg x)
      nlinarith only [k,sq_le_sq₀ h0.le (by norm_num) |>.mpr g]
    have c : 0≤x^6+2*x^5+3*x^4-8*x^3+3*x^2+2*x+1 := by
      obtain ⟨t,ht,e⟩ : ∃ t : ℝ, 0≤t ∧ x=1+t := ⟨x-1,by linarith,by ring⟩
      rw [e]
      ring_nf
      positivity
    linarith only [l, mul_nonneg (sq_nonneg (x-1)) c,
      mul_nonneg (mul_nonneg (by positivity : 0≤2*x) b) hy,
      mul_nonneg (by positivity : 0≤2*x^2+1) (sq_nonneg y)]
  have d : 0≤2*x^10-8*x^8-12*x^7+40*x^6-24*x^5+14*x^4-12*x^3-2*x^2+1 := by
    obtain ⟨t,ht,e⟩ : ∃ t : ℝ, 0≤t ∧ x=9/8+t := ⟨x-9/8,by linarith,by ring⟩
    rw [e]
    apply le_trans (show 0≤(110*t+24*t^2)*(t^2-1/4)^2 by positivity)
    apply sub_nonneg.mp
    ring_nf
    positivity
  apply le_of_mul_le_mul_right _ (show 0<2*x^2+1 by positivity)
  linarith only [mul_nonneg l (by positivity : 0≤2*x^2+1), d,
      sq_nonneg ((2*x^2+1)*y+x*(-3*x^3+2*x^2+2))]
private theorem aux (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : a*b*c*d=1) (g : 1≤a*b) :
    (a+b+c+d)^2+4*(1/a+1/b+1/c+1/d-4) ≤ (1+a^2)*(1+b^2)*(1+c^2)*(1+d^2) ∧
    (a+b+c+d)^2+6*(a+b+c+d-4) ≤ (1+a^2)*(1+b^2)*(1+c^2)*(1+d^2) := by
  let x := √(a*b)
  have hx : 0<x := by unfold x; positivity
  have gx : x^2=a*b := sq_sqrt (mul_pos ha hb).le
  have hx1 : 1≤x := by nlinarith
  have f : x^2*c*d=1 := by rw [gx,h]
  let y := a+b-2*x
  let z := c+d-2/x
  have hy : 0≤y := by unfold y; nlinarith [sq_nonneg (a-b)]
  have hz : 0≤z := by
    unfold z
    rw [sub_nonneg,div_le_iff₀ hx]
    have k := mul_nonneg (sq_nonneg x) (sq_nonneg (c-d))
    nlinarith only [k,f,mul_pos (add_pos hc hd) hx]
  have p : (1+a^2)*(1+b^2) = (x^2-1)^2+(2*x+y)^2 := by unfold y; rw [gx]; ring
  have q : x^4*((1+c^2)*(1+d^2)) = (x^2-1)^2+(2*x+x^2*z)^2 := by
    have t : 2*x+x^2*z=x^2*(c+d) := by unfold z; field_simp; ring
    rw [t]
    linarith only [congrArg (fun w : ℝ => w^2) f,congrArg (fun w : ℝ => x^2*w) f]
  have s : x*(a+b+c+d)=2*x^2+x*y+2+x*z := by unfold y z; field_simp; ring
  have t : x^2*(1/a+1/b+1/c+1/d)=2*x+y+2*x^3+x^4*z := by
    have i : 1/c=x^2*d := by rw [div_eq_iff hc.ne']; linarith only [f]
    have j : 1/d=x^2*c := by rw [div_eq_iff hd.ne']; linarith only [f]
    have k : x^2*(1/a+1/b)=a+b := by rw [gx]; field_simp; ring
    rw [i,j, mul_add,mul_add,k]
    unfold y z
    field_simp
    ring
  have v : x^4*((1+a^2)*(1+b^2)*(1+c^2)*(1+d^2) - (a+b+c+d)^2) = L x y z := by
    unfold L
    rw [← p,← q,← s]
    ring
  constructor
  · apply le_of_mul_le_mul_right _ (pow_pos hx 4)
    have e := first x y z hx1 hy hz
    rw [← t,← v] at e
    linear_combination e
  apply le_of_mul_le_mul_right _ (pow_pos hx 4)
  have b0 := second x y z hx1 hy hz
  unfold R at b0
  linarith only [v,b0,congrArg (fun w : ℝ => x^3*w) s]
theorem q30 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (h : a*b*c*d=1) :
    (a+b+c+d)^2+4*(1/a+1/b+1/c+1/d-4) ≤ (1+a^2)*(1+b^2)*(1+c^2)*(1+d^2) ∧
    (a+b+c+d)^2+6*(a+b+c+d-4) ≤ (1+a^2)*(1+b^2)*(1+c^2)*(1+d^2) := by
  rcases le_total 1 (a*b) with k|k
  · exact aux a b c d ha hb hc hd h k
  have m : 1≤c*d := by linarith only [h,mul_le_mul_of_nonneg_right k (mul_pos hc hd).le]
  have n := aux c d a b hc hd ha hb (by linarith only [h]) m
  rw [show c+d+a+b=a+b+c+d by ring,
      show 1/c+1/d+1/a+1/b=1/a+1/b+1/c+1/d by ring,
      show (1+c^2)*(1+d^2)*(1+a^2)*(1+b^2)=(1+a^2)*(1+b^2)*(1+c^2)*(1+d^2) by ring] at n
  exact n
end V2AE

#print axioms V2AE.q30
