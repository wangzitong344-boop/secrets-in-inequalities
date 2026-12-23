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
theorem ex111 (a b : ℝ) : 2*a*b ≤ a^2+b^2 := by nlinarith [sq_nonneg (a-b)]

theorem term9 (x y z a b c : ℝ) (h : y ≤ x) (j : z ≤ y) (m : b ≤ a) (n : c ≤ b) (p : 0 ≤ c) :
    0 ≤ a*(x-y)*(x-z)+b*(y-z)*(y-x)+c*(z-x)*(z-y) := by
  have hx := sub_nonneg.mpr h
  have hy := sub_nonneg.mpr j
  have hz := sub_nonneg.mpr (j.trans h)
  have ha := sub_nonneg.mpr m
  have hb := p.trans n
  linarith only [show 0 ≤ (a-b)*(x-y)*(x-z)+b*(x-y)^2+c*(x-z)*(y-z) by positivity]

theorem ex511 (a b c : ℝ) :
    (1/2)*(a-b)^2*(b-c)^2*(c-a)^2 ≤ a^6+b^6+c^6-3*a^2*b^2*c^2 := by
  linarith only [sq_nonneg (a*(c^2-a^2)-b*(b^2-c^2)),
    sq_nonneg (b*(a^2-b^2)-c*(c^2-a^2)),sq_nonneg (c*(b^2-c^2)-a*(a^2-b^2))]

theorem ex516 (p q r x y z : ℝ) (h : x^2+y^2+z^2-x*y-y*z-z*x=3) :
    (q-r)*x+(r-p)*y+(p-q)*z ≤ 2*√(p^2+q^2+r^2-p*q-q*r-r*p) := by
  have g : 0 ≤ p^2+q^2+r^2-p*q-q*r-r*p := by
    linarith only [sq_nonneg (p-q),sq_nonneg (q-r),sq_nonneg (r-p)]
  have e := Real.sq_sqrt g
  have j : ((q-r)*x+(r-p)*y+(p-q)*z)^2 ≤ 4*(p^2+q^2+r^2-p*q-q*r-r*p) := by
    linarith only [congrArg (fun t : ℝ => t*(p^2+q^2+r^2-p*q-q*r-r*p)) h,
      sq_nonneg (p*(2*x-y-z)+q*(2*y-z-x)+r*(2*z-x-y))]
  exact le_of_sq_le_sq (by linarith only [e,j]) (by positivity)

theorem ex516_attain (p q r : ℝ) :
    ∃ x y z : ℝ, x^2+y^2+z^2-x*y-y*z-z*x=3 ∧
    (q-r)*x+(r-p)*y+(p-q)*z=2*√(p^2+q^2+r^2-p*q-q*r-r*p) := by
  let d := √(p^2+q^2+r^2-p*q-q*r-r*p)
  have e : d^2 = p^2+q^2+r^2-p*q-q*r-r*p := Real.sq_sqrt
    (by linarith only [sq_nonneg (p-q),sq_nonneg (q-r),sq_nonneg (r-p)])
  by_cases h : d = 0
  · refine ⟨0,-1,1,by norm_num,?_⟩
    rw [h] at e
    have eq : (q-r)^2+(r-p)^2+(p-q)^2 = 0 := by linarith
    have h1 : r-p = 0 := by nlinarith [sq_nonneg (q-r),sq_nonneg (p-q)]
    have h2 : p-q = 0 := by nlinarith [sq_nonneg (q-r),sq_nonneg (r-p)]
    change _ = 2*d
    rw [h,h1,h2]; ring
  refine ⟨(q-r)/d,(r-p)/d,(p-q)/d,?_,?_⟩
  · field_simp; linear_combination -3*d^6*e
  · change _ = 2*d
    field_simp; linarith only [e]

theorem ex532 (a b c : ℝ) : 4/7*(a^4+b^4+c^4) ≤ (a+b)^4+(b+c)^4+(c+a)^4 := by
  linarith only [sq_nonneg ((a+b)^2-(b+c)^2),sq_nonneg ((b+c)^2-(c+a)^2),
    sq_nonneg ((c+a)^2-(a+b)^2),sq_nonneg ((a+b+c)^2)]

theorem ex533 (a b c : ℝ) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    2 ≤ ((a+b)/(a-b))^2+((b+c)/(b-c))^2+((c+a)/(c-a))^2 := by
  have e : (a+b)/(a-b)*((b+c)/(b-c))+(b+c)/(b-c)*((c+a)/(c-a))+
      (c+a)/(c-a)*((a+b)/(a-b)) = -1 := by
    field_simp [sub_ne_zero.mpr hab,sub_ne_zero.mpr hbc,sub_ne_zero.mpr hca]
    ring
  linarith only [e,sq_nonneg ((a+b)/(a-b)+(b+c)/(b-c)+(c+a)/(c-a))]

theorem ex537 (a b c : ℝ) : 0 ≤ a*(a+b)^5+b*(b+c)^5+c*(c+a)^5 := by
  have aux (x y : ℝ) : 0 ≤ (x^2+y^2)*(x^2-x*y-y^2)^2 := by positivity
  linarith only [aux (b+c) (c+a),aux (c+a) (a+b),aux (a+b) (b+c)]

theorem ex5310_aux (a b c k : ℝ) :
    0 ≤ 6*(a^4+b^4+c^4)+(2*k^2-6)*(a^2*b^2+b^2*c^2+c^2*a^2)+
    (6*k-2*k^2)*a*b*c*(a+b+c)-6*k*(a^3*b+b^3*c+c^3*a) := by
  linarith only [sq_nonneg (a^2-2*b^2+c^2+k*b*c-k*c*a),
    sq_nonneg (b^2-2*c^2+a^2+k*c*a-k*a*b),sq_nonneg (c^2-2*a^2+b^2+k*a*b-k*b*c)]

theorem ex5310 (a b c : ℝ) :
    √3*(a^3*b+b^3*c+c^3*a) ≤ a^4+b^4+c^4+(√3-1)*a*b*c*(a+b+c) := by
  have g := ex5310_aux a b c (√3)
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at g
  linarith only [g]

theorem vasile (a b c : ℝ) : 3*(a^3*b+b^3*c+c^3*a) ≤ (a^2+b^2+c^2)^2 := by
  linarith only [ex5310_aux a b c 3]

theorem ex5311 (x y z u v : ℝ) :
    u*v*(x^3*(y+z)+y^3*(z+x)+z^3*(x+y)-2*(x^2*y*z+y^2*z*x+z^2*x*y)) ≤
    u^2*(x^4+y^4+z^4-x^2*y^2-y^2*z^2-z^2*x^2)+
    v^2*(x^2*y^2+y^2*z^2+z^2*x^2-x^2*y*z-y^2*z*x-z^2*x*y) := by
  linarith only [sq_nonneg (u*(x^2-y^2)-v*z*(x-y)),sq_nonneg (u*(y^2-z^2)-v*x*(y-z)),
    sq_nonneg (u*(z^2-x^2)-v*y*(z-x))]

theorem ex5312 (a b c d : ℝ) (h : a^2+b^2+c^2+d^2 = 1) :
    (a+b)^4+(b+c)^4+(c+d)^4+(d+a)^4+(a+c)^4+(d+b)^4 ≤ 6 := by
  have e : (a^2+b^2+c^2+d^2)^2=1 := by rw [h]; norm_num
  linarith only [e,sq_nonneg ((a-b)^2),sq_nonneg ((b-c)^2),sq_nonneg ((c-d)^2),
    sq_nonneg ((d-a)^2),sq_nonneg ((a-c)^2),sq_nonneg ((d-b)^2)]

theorem ex5313 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (h : (a+b+c+d)^2 = 3*(a^2+b^2+c^2+d^2)) :
    (a+b+c+d)^3 ≤ 27*(a*b*c+b*c*d+c*d*a+d*a*b) := by
  have e := congrArg (fun t : ℝ => t*(a+b+c+d)) h
  dsimp at e
  linarith only [e,mul_nonneg ha (sq_nonneg (3*a-(a+b+c+d))),
    mul_nonneg hb (sq_nonneg (3*b-(a+b+c+d))),mul_nonneg hc (sq_nonneg (3*c-(a+b+c+d))),
    mul_nonneg hd (sq_nonneg (3*d-(a+b+c+d)))]

theorem ex5314 (a b c d : ℝ) (h : a+b+c+d=2) :
    2*(a-b)*(c-d) ≤ a^4+b^4+c^4+d^4-4*a*b*c*d := by
  have e : 0 ≤ (a+b)^2+(c+d)^2-2 := by nlinarith [sq_nonneg (a+b-(c+d))]
  linarith only [mul_nonneg (sq_nonneg (a-b)) e,mul_nonneg (sq_nonneg (c-d)) e,
    sq_nonneg (a^2+b^2-c^2-d^2),sq_nonneg (a-b-(c-d))]

theorem ex544 (a b c : ℝ) : (1+a)*(1+b)*(1+c) ≤ 2*(1+a*b*c)+√(2*(1+a^2)*(1+b^2)*(1+c^2)) := by
  rw [← sub_le_iff_le_add']
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  linarith only [sq_nonneg (a*b+b*c+c*a+a*b*c-1-a-b-c)]

theorem ex549 (a b c d : ℝ) : (a+b+c+d-a*b*c-b*c*d-c*d*a-d*a*b)^2 ≤
    (1+a^2)*(1+b^2)*(1+c^2)*(1+d^2) := by
  linarith only [sq_nonneg (1+a*b*c*d-a*b-b*c-c*d-d*a-a*c-b*d)]

theorem ex795c : ((4:ℝ)^5/3+3^5/3+3^5/4)^2 < 3*(4^8+3^8+3^8) := by norm_num
theorem original204 : let a : ℝ := 312841/500000
                      let k : ℝ := 1893660543/100000000
                      (a^3+1)/a^2+k*(a/(a+1)+1) < 1+3/2*k := by norm_num
end Rev

#print axioms Rev.ex111
#print axioms Rev.term9
#print axioms Rev.ex511
#print axioms Rev.ex516
#print axioms Rev.ex516_attain
#print axioms Rev.ex532
#print axioms Rev.ex533
#print axioms Rev.ex537
#print axioms Rev.ex5310_aux
#print axioms Rev.ex5310
#print axioms Rev.vasile
#print axioms Rev.ex5311
#print axioms Rev.ex5312
#print axioms Rev.ex5313
#print axioms Rev.ex5314
#print axioms Rev.ex544
#print axioms Rev.ex549
#print axioms Rev.ex795c
#print axioms Rev.original204
