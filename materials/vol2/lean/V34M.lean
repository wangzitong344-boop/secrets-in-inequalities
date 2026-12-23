import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace V34
private lemma rootTerm (a b k : ℝ) (ha : 0≤a) (hb : 0<b) (hk : 0<k) :
    1 ≤ Real.sqrt (1+(k+1)*a/b) ∧
    1/((Real.sqrt (1+(k+1)*a/b))^2+k) = b/((k+1)*(a+b)) := by
  have e := Real.sq_sqrt (show 0≤1+(k+1)*a/b by positivity)
  constructor
  · nlinarith [Real.sqrt_nonneg (1+(k+1)*a/b),show 0 ≤ (k+1)*a/b by positivity]
  · rw [e,div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    <;> ring

private lemma fourTerms (a b c d k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (u : 0<b+c+d) (v : 0<c+d+a) (w : 0<d+a+b) (z : 0<a+b+c) (hk : 0<k)
    (R : ℝ) (bound : ∀ x y z t : ℝ, 1≤x → 1≤y → 1≤z → 1≤t →
       1/(x^2+k)+1/(y^2+k)+1/(z^2+k)+1/(t^2+k)=3/(k+1) → R ≤ x+y+z+t) :
    R ≤ Real.sqrt (1+(k+1)*a/(b+c+d))+Real.sqrt (1+(k+1)*b/(c+d+a))+
       Real.sqrt (1+(k+1)*c/(d+a+b))+Real.sqrt (1+(k+1)*d/(a+b+c)) := by
  obtain ⟨p1,e1⟩ := rootTerm a _ k ha u hk
  obtain ⟨p2,e2⟩ := rootTerm b _ k hb v hk
  obtain ⟨p3,e3⟩ := rootTerm c _ k hc w hk
  obtain ⟨p4,e4⟩ := rootTerm d _ k hd z hk
  apply bound _ _ _ _ p1 p2 p3 p4
  rw [e1,e2,e3,e4,show b+(c+d+a)=a+(b+c+d) by ring,show c+(d+a+b)=a+(b+c+d) by ring,
    show d+(a+b+c)=a+(b+c+d) by ring,← add_div,← add_div,← add_div,div_eq_div_iff (by positivity) (by positivity)]
  ring

private lemma tangent (x m k : ℝ) (hk : 0<k) (h : k ≤ m^2+2*m*x) :
    (m^2+k)+2*m*(m-x) ≤ (m^2+k)^2*(1/(x^2+k)) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg (sq_nonneg (x-m)) (sub_nonneg.mpr h)]

theorem prac36 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (u : 0<b+c+d) (v : 0<c+d+a) (w : 0<d+a+b) (z : 0<a+b+c) :
    7 < Real.sqrt (1+7*a/(b+c+d))+Real.sqrt (1+7*b/(c+d+a))+
       Real.sqrt (1+7*c/(d+a+b))+Real.sqrt (1+7*d/(a+b+c)) ∧
    4*Real.sqrt 2 ≤ Real.sqrt (1+3*a/(b+c+d))+Real.sqrt (1+3*b/(c+d+a))+
       Real.sqrt (1+3*c/(d+a+b))+Real.sqrt (1+3*d/(a+b+c)) := by
  constructor
  · have h := fourTerms a b c d 6 ha hb hc hd u v w z (by norm_num) (71/10) (by
      intro x y z t X Y Z T e
      have q (a : ℝ) (ha : 1≤a) := tangent a (7/4) 6 (by norm_num) (by linarith)
      linarith only [q x X,q y Y,q z Z,q t T,e])
    norm_num at h
    linarith
  · have h := fourTerms a b c d 2 ha hb hc hd u v w z (by norm_num) (4*Real.sqrt 2) (by
      intro x y z t X Y Z T e
      have h2 := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
      have q (a : ℝ) (ha : 1≤a) : (4:ℝ)+2*Real.sqrt 2*(Real.sqrt 2-a) ≤ 16*(1/(a^2+2)) := by
        have g := tangent a (Real.sqrt 2) 2 (by norm_num) (by nlinarith [Real.sqrt_nonneg 2])
        rw [h2] at g
        linarith
      apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt 2 by positivity)
      linarith only [h2,q x X,q y Y,q z Z,q t T,e])
    norm_num at h
    exact h

private lemma smallLast (x y z t : ℝ) (T : 1≤t) (X : t≤x) (Y : t≤y) (Z : t≤z)
    (e : 1/(x^2+15)+1/(y^2+15)+1/(z^2+15)+1/(t^2+15)=3/(15+1)) : 10≤x+y+z+t := by
  by_contra! B
  let m := (10-t)/3
  have mt : t=10-3*m := by dsimp [m]; ring
  have ml : 5/2≤m := by linarith
  have mh : m≤3 := by linarith
  have q (a : ℝ) (ha : t≤a) := tangent a m 15 (by norm_num) (by nlinarith [mul_nonneg (show 0≤m-1 by linarith) (show 0≤3-m by linarith),congrArg (fun r : ℝ => m*r) mt])
  have L : 3/(m^2+15) < 1/(x^2+15)+1/(y^2+15)+1/(z^2+15) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (m^2+15)^2 by positivity)
    rw [← mul_div_assoc,show (m^2+15)^2*3/(m^2+15)=3*(m^2+15) by field_simp;ring]
    linarith only [q x X,q y Y,q z Z,mul_pos (show 0<m by linarith) (show 0<3*m-x-y-z by linarith)]
  have U : 3/((15:ℝ)+1) ≤ 3/(m^2+15)+1/(t^2+15) := by
    rw [mt,div_add_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
    have r : 0 ≤ 27*m^3-99*m^2+5*m+195 := by
      nlinarith only [mul_nonneg (sq_nonneg (m-5/2)) (show 0≤27*m+36 by linarith),ml]
    linarith only [mul_nonneg (show 0≤3-m by linarith) r]
  linarith only [L,U,e]

theorem ex337 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (u : 0<b+c+d) (v : 0<c+d+a) (w : 0<d+a+b) (z : 0<a+b+c) :
    10 ≤ Real.sqrt (1+16*a/(b+c+d))+Real.sqrt (1+16*b/(c+d+a))+
       Real.sqrt (1+16*c/(d+a+b))+Real.sqrt (1+16*d/(a+b+c)) := by
  have h := fourTerms a b c d 15 ha hb hc hd u v w z (by norm_num) 10 (by
    intro x y z t X Y Z T e
    rcases le_total x y with p|p <;> rcases le_total z t with q|q
    · rcases le_total x z with g|g
      · linarith only [smallLast y z t x X p g (g.trans q) (by linarith only [e])]
      · linarith only [smallLast x y t z Z g (g.trans p) q (by linarith only [e])]
    · rcases le_total x t with g|g
      · linarith only [smallLast y z t x X p (g.trans q) g (by linarith only [e])]
      · exact smallLast x y z t T g (g.trans p) q e
    · rcases le_total y z with g|g
      · linarith only [smallLast x z t y Y p g (g.trans q) (by linarith only [e])]
      · linarith only [smallLast x y t z Z (g.trans p) g q (by linarith only [e])]
    · rcases le_total y t with g|g
      · linarith only [smallLast x z t y Y p (g.trans q) g (by linarith only [e])]
      · exact smallLast x y z t T (g.trans p) g q e)
  norm_num at h
  exact h

end V34

#print axioms V34.prac36
#print axioms V34.ex337
