import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 30000000
set_option maxRecDepth 8000
namespace V2Z

private theorem cyclicGap (G : ℝ → ℝ → ℝ → ℝ)
    (rot : ∀ a b c, G a b c = G b c a)
    (up : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ G (x+y+z) (y+z) z)
    (dn : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ G (y+z) (x+y+z) z)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ G a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ G u v w := by
    rcases le_total v u with h | h
    · convert up (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert dn (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · rw [← rot c a b]
      exact aux c a b hb j (j.trans h)
  · rcases le_total a b with j | j
    · rw [rot]
      exact aux b c a ha j h
    · rw [← rot c a b]
      exact aux c a b hb (j.trans h) j

private theorem root3 (a : ℝ) (ha : 0<a) : ∃ x : ℝ, 0<x ∧ x^3=a := by
  refine ⟨a ^ (1/3:ℝ), by positivity, ?_⟩
  rw [← Real.rpow_mul_natCast ha.le]
  norm_num
private theorem rootprod (x y z : ℝ) (h : x^3*y^3*z^3=1) : x*y*z=1 := by
  have e : (x*y*z)^3 = 1 := by rw [mul_pow,mul_pow,h]
  have t : (x*y*z-1)*((x*y*z)^2+x*y*z+1)=0 := by linarith only [e]
  rcases mul_eq_zero.mp t with m|m
  · linarith
  nlinarith only [m,sq_nonneg (x*y*z+1/2)]
private noncomputable def G (a b c : ℝ) :=
  a^12+b^12+c^12+3*(a*b*c)^4 - (a^6+b^6+c^6)*(a*b*c)^2 - (a^6*b^6+b^6*c^6+c^6*a^6)
    - 3*(a*b*c)^2 * min ((a^3-b^3)^2) (min ((b^3-c^3)^2) ((c^3-a^3)^2))
private theorem rot (a b c : ℝ) : G a b c = G b c a := by
  unfold G
  rw [← min_assoc, min_comm (min _ _)]
  simp only [min_assoc,min_left_comm,min_comm]
  ring
private theorem sw (a b c : ℝ) : G a b c = G b a c := by
  unfold G
  rw [sub_sq_comm (b^3) (a^3), sub_sq_comm (c^3) (b^3), sub_sq_comm (a^3) (c^3)]
  simp only [min_assoc,min_left_comm,min_comm]
  ring
private theorem mid (a b c : ℝ) (hc : 0≤c) (hba : b≤a) (hcb : c≤b) :
    0 ≤ G a b c := by
  have p (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
      let i := x+y+z
      let j := y+z
      let k := z
      0 ≤ 2*(i^12+j^12+k^12+3*(i*j*k)^4-(i^6+j^6+k^6)*(i*j*k)^2-(i^6*j^6+j^6*k^6+k^6*i^6))
        -3*(i*j*k)^2*((i^3-j^3)^2+(j^3-k^3)^2) := by
    dsimp
    ring_nf
    positivity
  have h := p (a-b) (b-c) c (sub_nonneg.mpr hba) (sub_nonneg.mpr hcb) hc
  dsimp at h
  rw [show a-b+(b-c)+c=a by ring, show b-c+c=b by ring] at h
  let v := min ((a^3-b^3)^2) (min ((b^3-c^3)^2) ((c^3-a^3)^2))
  have e : v≤(a^3-b^3)^2 := min_le_left _ _
  have f : v≤(b^3-c^3)^2 := (min_le_right _ _).trans (min_le_left _ _)
  have t := mul_le_mul_of_nonneg_left (add_le_add e f) (sq_nonneg (a*b*c))
  unfold v at t
  unfold G
  linarith only [t,h]
theorem q12 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a*b*c=1) :
    a+b+c+(a*b+b*c+c*a)+3*min ((√a-√b)^2) (min ((√b-√c)^2) ((√c-√a)^2)) ≤ a^2+b^2+c^2+3 := by
  obtain ⟨x,hx,ex⟩ := root3 (√a) (by positivity)
  obtain ⟨y,hy,ey⟩ := root3 (√b) (by positivity)
  obtain ⟨z,hz,ez⟩ := root3 (√c) (by positivity)
  have hp : x*y*z=1 := by
    apply rootprod
    rw [ex,ey,ez,← Real.sqrt_mul ha.le,← Real.sqrt_mul (by positivity),h,Real.sqrt_one]
  have aux (i j k : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) : 0≤ G (i+j+k) (j+k) k :=
    mid _ _ _ hk (by linarith) (by linarith)
  have m := cyclicGap G rot aux (by intro i j k hi hj hk; rw [sw]; exact aux i j k hi hj hk) x y z hx.le hy.le hz.le
  unfold G at m
  rw [hp] at m
  rw [← ex,← ey,← ez,← Real.sq_sqrt ha.le,← Real.sq_sqrt hb.le,← Real.sq_sqrt hc.le,← ex,← ey,← ez]
  linarith only [m]
end V2Z

#print axioms V2Z.q12
