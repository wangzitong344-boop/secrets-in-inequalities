import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Ring
namespace Expansion
set_option maxHeartbeats 1600000
def F (a b c : ℝ) : ℝ :=
  (a^3+b^3+c^3)^2-2*(a^5*b+b^5*c+c^5*a)-a*b*c*(a^3+b^3+c^3)
def G (x y z : ℝ) := F (x+y+z) (y+z) z
theorem rearrangement (a b c : ℝ) :
    (2*a^4+c^4-2*a^2*b^2)*(a-b)^2 + (2*b^4+a^4-2*b^2*c^2)*(b-c)^2 +
    (2*c^4+b^4-2*c^2*a^2)*(c-a)^2 - (a^2-b^2)*(b^2-c^2)*(a^2-c^2) =
    2*F a b c := by unfold F; ring
theorem p194 (x y z : ℝ) :
    G x y z = (x^2+x*y+y^2)*z^4+4*(y^3-2*x^2*y-x*y^2)*z^3+
      (4*x^4-2*x^3*y-12*x^2*y^2+10*y^4)*z^2+
      (4*x^5+9*x^4*y+2*x^3*y^2-2*x^2*y^3+5*x*y^4+8*y^5)*z+
      x^6+4*x^5*y+5*x^4*y^2+2*x^3*y^3+x^2*y^4+2*x*y^5+2*y^6 := by
  unfold G F
  ring
end Expansion

#print axioms Expansion.rearrangement
#print axioms Expansion.p194
