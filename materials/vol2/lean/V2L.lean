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
namespace V2L
private noncomputable def G (a b c d : ℝ) :=
  2*√3*(a+b+c+d)^3-9*(a*b*(a+2*b+3*c)+b*c*(b+2*c+3*d)+c*d*(c+2*d+3*a)+d*a*(d+2*a+3*b))

theorem ex256 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hs : a+b+c+d=3) :
    a*b*(a+2*b+3*c)+b*c*(b+2*c+3*d)+c*d*(c+2*d+3*a)+d*a*(d+2*a+3*b) ≤ 6*√3 := by
  have h3 := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have h0 := Real.sqrt_nonneg 3
  have h1 : 0 ≤ √3-27/16 := by nlinarith
  have bd (u v : ℝ) (hu : 0≤u) (hv : 0≤v) :
      9*v*(u^2-v^2) ≤ 2*√3*u^3 := by
    have m : 0 ≤ √3*(u-√3*v)^2*(2*u+√3*v) := by positivity
    linarith only [m, congrArg (fun w : ℝ => w*(u^2*v)) h3, congrArg (fun w : ℝ => w^2*v^3) h3]
  have base (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0≤G x y z 0 := by
    unfold G
    rcases le_total (x+z) y with l|l
    · linarith only [bd (x+y+z) y (by positivity) hy,
        mul_nonneg (mul_nonneg hy hz) (sub_nonneg.mpr l)]
    linarith only [bd (x+y+z) (x+z) (by positivity) (by positivity),
      mul_nonneg (mul_nonneg hy hx) (sub_nonneg.mpr l)]
  have low (x y z t : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (ht : 0≤t) :
      0≤G (x+t) (y+t) (z+t) t := by
    have q := base x y z hx hy hz
    have m : 0 ≤ (√3-27/16)*t*(24*(x+y+z)^2+96*(x+y+z)*t+128*t^2) := by positivity
    unfold G at q ⊢
    linarith only [q,m,mul_nonneg ht (sq_nonneg (x-y+z))]
  have aux (a b c d : ℝ) (i : d≤a) (j : d≤b) (k : d≤c) (l : 0≤d) : 0≤G a b c d := by
    convert low (a-d) (b-d) (c-d) d (sub_nonneg.mpr i) (sub_nonneg.mpr j)
      (sub_nonneg.mpr k) l using 2 <;> ring
  have rot (a b c d : ℝ) : G a b c d = G b c d a := by unfold G; ring
  have H : 0 ≤ G a b c d := by
    rcases le_total a b with ab|ab <;> rcases le_total c d with cd|cd
    · rcases le_total a c with h|h
      · rw [rot]; exact aux b c d a (by linarith) (by linarith) (by linarith) ha
      · rw [←rot d a b c]; exact aux d a b c (by linarith) (by linarith) (by linarith) hc
    · rcases le_total a d with h|h
      · rw [rot]; exact aux b c d a (by linarith) (by linarith) (by linarith) ha
      · exact aux a b c d (by linarith) (by linarith) (by linarith) hd
    · rcases le_total b c with h|h
      · rw [rot,rot]; exact aux c d a b (by linarith) (by linarith) (by linarith) hb
      · rw [←rot d a b c]; exact aux d a b c (by linarith) (by linarith) (by linarith) hc
    · rcases le_total b d with h|h
      · rw [rot,rot]; exact aux c d a b (by linarith) (by linarith) (by linarith) hb
      · exact aux a b c d (by linarith) (by linarith) (by linarith) hd
  unfold G at H
  rw [hs] at H
  linarith only [H]

theorem q1_eq : ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a<b+c ∧ b<c+a ∧ c<a+b ∧ a+b+c=3 ∧
    a^2+b^2+c^2+(4/3)*a*b*c=13/3 := by
  exact ⟨1,1,1,by norm_num⟩
end V2L

#print axioms V2L.ex256
#print axioms V2L.q1_eq
