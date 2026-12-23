import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 3000000
namespace Last
private theorem pair96 (m n x y : ℝ) (hn : 0 ≤ n) (hm : n ≤ m)
    (hx : 4*x ≤ m^2) (hy : 4*y ≤ n^2) (hs : 3*(x+y)=m^2+n^2-m*n) :
    0 ≤ 2*(x^2+y^2)-4*(m^2*x+n^2*y)-28*x*y+m^4+n^4 := by
  have hmn : 0 ≤ 4*m*n-m^2-n^2 := by linarith
  have he : x = (m^2+n^2-m*n)/3-y := by linarith
  rw [he]
  by_cases h : 0 ≤ 26*m*n-11*(m^2+n^2)
  · have h1 := mul_nonneg h (sq_nonneg (m-n))
    linarith only [h1, sq_nonneg (48*y-5*m^2-11*n^2+8*m*n)]
  · have hh : 5*n ≤ 3*m := by
      by_contra! hh
      linarith only [h, sq_nonneg n, mul_nonneg (sub_nonneg.mpr hh.le) hn, mul_nonneg (sub_nonneg.mpr hm) hn,
        mul_nonneg (sub_nonneg.mpr hh.le) (sub_nonneg.mpr hm)]
    have hd : 0 ≤ 5*m^2-n^2-8*m*n := by
      linarith only [h, sq_nonneg (3*m-5*n), sq_nonneg n,
        mul_nonneg (sub_nonneg.mpr hh) hn]
    have h1 := mul_nonneg (sq_nonneg (2*n-m)) hmn
    have h2 := mul_nonneg hd (sub_nonneg.mpr hy)
    linarith only [h1, h2, sq_nonneg (n^2-4*y)]
theorem q96 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : (a+b+c+d)^2=3*(a^2+b^2+c^2+d^2)) :
    28*a*b*c*d ≤ a^4+b^4+c^4+d^4 := by
  have hx : 4*(a*b) ≤ (a+b)^2 := by linarith only [sq_nonneg (a-b)]
  have hy : 4*(c*d) ≤ (c+d)^2 := by linarith only [sq_nonneg (c-d)]
  rcases le_total (c+d) (a+b) with h1 | h1
  · linarith only [pair96 (a+b) (c+d) (a*b) (c*d) (by positivity) h1 hx hy (by linarith only [h])]
  · linarith only [pair96 (c+d) (a+b) (c*d) (a*b) (by positivity) h1 hy hx (by linarith only [h])]

end Last

#print axioms Last.q96
