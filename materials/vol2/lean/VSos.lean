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
theorem ex121a (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a/b+b/c+c/a-3 = ((3*c+a-b)*(a-b)^2+(3*a+b-c)*(b-c)^2+(3*b+c-a)*(c-a)^2)/(6*a*b*c) := by
  field_simp
  ring
theorem ex121b (a b c : ℝ) :
    a^4+b^4+c^4+a*b*c*(a+b+c)-a^3*(b+c)-b^3*(c+a)-c^3*(a+b) =
    ((a^2+b^2-c^2)*(a-b)^2+(b^2+c^2-a^2)*(b-c)^2+(c^2+a^2-b^2)*(c-a)^2)/2 := by ring
theorem ex122 (a b c m n p : ℝ) :
    m*(a-b)*(a-c)+n*(b-c)*(b-a)+p*(c-a)*(c-b) =
    ((m+n-p)*(a-b)^2+(n+p-m)*(b-c)^2+(p+m-n)*(c-a)^2)/2 := by ring
theorem ex123 (a b c : ℝ) (ha : 2*a^2+b*c ≠ 0) (hb : 2*b^2+c*a ≠ 0)
    (hc : 2*c^2+a*b ≠ 0) (hq : a*b+b*c+c*a ≠ 0) :
    1/(2*a^2+b*c)+1/(2*b^2+c*a)+1/(2*c^2+a*b)-3/(a*b+b*c+c*a) =
    ((2*a*b-a*c-b*c)*(a-b)^2/((2*b^2+c*a)*(2*a^2+b*c))+
     (2*b*c-b*a-c*a)*(b-c)^2/((2*c^2+a*b)*(2*b^2+c*a))+
     (2*c*a-c*b-a*b)*(c-a)^2/((2*a^2+b*c)*(2*c^2+a*b)))/(a*b+b*c+c*a) := by
  field_simp
  ring
theorem ex124 (a b c k : ℝ) (ha : b^2+c^2+k*a^2 ≠ 0) (hb : c^2+a^2+k*b^2 ≠ 0)
    (hc : a^2+b^2+k*c^2 ≠ 0) (hk : k+2 ≠ 0) :
    a*b/(a^2+b^2+k*c^2)+b*c/(b^2+c^2+k*a^2)+c*a/(c^2+a^2+k*b^2)-3/(k+2) =
    ((-(k+2)/(a^2+b^2+k*c^2)+k*(k-1)*(a+b)^2/((b^2+c^2+k*a^2)*(c^2+a^2+k*b^2)))*(a-b)^2+
     (-(k+2)/(b^2+c^2+k*a^2)+k*(k-1)*(b+c)^2/((c^2+a^2+k*b^2)*(a^2+b^2+k*c^2)))*(b-c)^2+
     (-(k+2)/(c^2+a^2+k*b^2)+k*(k-1)*(c+a)^2/((a^2+b^2+k*c^2)*(b^2+c^2+k*a^2)))*(c-a)^2)/(2*(k+2)) := by
  apply (eq_div_iff (show 2*(k+2) ≠ 0 by positivity)).mpr
  rw [sub_mul, show 3/(k+2)*(2*(k+2))=6 by field_simp; ring]
  have aux (x y z : ℝ) (hx : y^2+z^2+k*x^2 ≠ 0) (hy : z^2+x^2+k*y^2 ≠ 0) :
      (x^2-y^2)*((z^2+x^2+k*y^2)⁻¹-(y^2+z^2+k*x^2)⁻¹) =
      (k-1)*(x+y)^2*(x-y)^2*((y^2+z^2+k*x^2)⁻¹*(z^2+x^2+k*y^2)⁻¹) := by
    linear_combination (x^2-y^2)*(y^2+z^2+k*x^2)⁻¹ * (mul_inv_cancel₀ hy) -
      (x^2-y^2)*(z^2+x^2+k*y^2)⁻¹ * (mul_inv_cancel₀ hx)
  simp only [div_eq_mul_inv, mul_inv_rev]
  linear_combination 2 * (mul_inv_cancel₀ ha) + 2 * (mul_inv_cancel₀ hb) + 2 * (mul_inv_cancel₀ hc)
    + k * (aux a b c ha hb) + k * (aux b c a hb hc) + k * (aux c a b hc ha)
end Rev

#print axioms Rev.ex121a
#print axioms Rev.ex121b
#print axioms Rev.ex122
#print axioms Rev.ex123
#print axioms Rev.ex124
