import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace V2AG
private theorem pos (x A B : ℝ) (hx : 1≤x) (hA : 2*x≤A) (hB : 2≤B) :
    (x*(2*x+2*B+A*x))/((x+B)^2+(x+B)*A*x+x^4) +
    (x*(2*x+2*A*x+B))/(x^2*(1+A)^2+x*(1+A)*B+1) ≤
    (6+A)/(9+3*A+x^2)+(6*x^2+x*B)/(9*x^2+3*x*B+1) := by
  obtain ⟨y,hy,rfl⟩ : ∃ y : ℝ, 0≤y ∧ A=2*x+y := ⟨A-2*x,by linarith,by ring⟩
  obtain ⟨z,hz,rfl⟩ : ∃ z : ℝ, 0≤z ∧ B=2+z := ⟨B-2,by linarith,by ring⟩
  obtain ⟨t,ht,rfl⟩ : ∃ t : ℝ, 0≤t ∧ x=1+t := ⟨x-1,by linarith,by ring⟩
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply sub_nonneg.mp
  ring_nf
  positivity
private theorem pair (a b k : ℝ) (ha : 0<a) (hb : 0<b) (hk : 0<k) :
    1/(k+a)+1/(k+b)=(2*k+(a+b))/(k^2+k*(a+b)+a*b) := by
  field_simp
  ring
private theorem aux (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : a*b*c*d=1) (g : 1≤a*b) :
    1/(1+(c+d)+a)+1/(1+(c+d)+b)+(1/(1+(a+b)+c)+1/(1+(a+b)+d)) ≤
      1/(3+a)+1/(3+b)+(1/(3+c)+1/(3+d)) := by
  let x := √(a*b)
  have hx : 0<x := by unfold x; positivity
  have gx : x^2=a*b := sq_sqrt (mul_pos ha hb).le
  have hx1 : 1≤x := by nlinarith
  have f : x^2*(c*d)=1 := by rw [gx]; linarith only [h]
  have hy : 2*x≤a+b := by nlinarith [sq_nonneg (a-b)]
  have hz : 2≤x*(c+d) := by
    have k := mul_nonneg (sq_nonneg x) (sq_nonneg (c-d))
    nlinarith only [k,f,mul_pos hx (add_pos hc hd)]
  rw [pair a b _ ha hb (by positivity),pair c d _ hc hd (by positivity),
    pair a b _ ha hb (by positivity),pair c d _ hc hd (by positivity)]
  have k := pos x (a+b) (x*(c+d)) hx1 hy hz
  have t : x^2≠0 := by positivity
  rw [← mul_div_mul_left (2*(1+(c+d))+(a+b)) _ t,
      ← mul_div_mul_left (2*(1+(a+b))+(c+d)) _ t,← mul_div_mul_left (2*3+(c+d)) _ t,
      ←gx,
      show x^2*((1+(a+b))^2+(1+(a+b))*(c+d)+c*d)=
        x^2*(1+(a+b))^2+x*(1+(a+b))*(x*(c+d))+1 by linarith only [f],
      show x^2*(3^2+3*(c+d)+c*d)=9*x^2+3*x*(x*(c+d))+1 by linarith only [f]]
  convert k using 1 <;> ring
theorem ex238 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : a*b*c*d=1) :
    let S := a+b+c+d
    1/(1+S-a)+1/(1+S-b)+1/(1+S-c)+1/(1+S-d) ≤ 1/(3+a)+1/(3+b)+1/(3+c)+1/(3+d) := by
  dsimp
  rw [show 1+(a+b+c+d)-a = 1+(c+d)+b by ring,
    show 1+(a+b+c+d)-b = 1+(c+d)+a by ring,
    show 1+(a+b+c+d)-c = 1+(a+b)+d by ring,
    show 1+(a+b+c+d)-d = 1+(a+b)+c by ring]
  rcases le_total 1 (a*b) with k|k
  · linarith only [aux a b c d ha hb hc hd h k]
  have m : 1≤c*d := by linarith only [h,mul_le_mul_of_nonneg_right k (mul_pos hc hd).le]
  linarith only [aux c d a b hc hd ha hb (by linarith only [h]) m]
end V2AG

#print axioms V2AG.ex238
