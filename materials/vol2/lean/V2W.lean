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
namespace V2W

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


private noncomputable def Gexq11aa (a b c : ℝ) := -81*a^6*b^6 - 81*a^6*c^6 - 162*a^4*b^4*c^4 - 81*a^2*b^2*c^2*(a^6 + b^6 + c^6) - 81*b^6*c^6 + 8*(a^3 + b^3 + c^3)^4
theorem exq11aa (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    81*(2*(a*b*c)^4+(a^6+b^6+c^6)*(a*b*c)^2+a^6*b^6+b^6*c^6+c^6*a^6) ≤ 8*(a^3+b^3+c^3)^4 := by
  have g := cyclicGap Gexq11aa (by intros; unfold Gexq11aa; ring) (by
      intro x y z hx hy hz
      unfold Gexq11aa
      ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gexq11aa
      ring_nf; positivity) a b c ha hb hc
  unfold Gexq11aa at g
  linarith only [g]

private noncomputable def Gexq11bb (a b c : ℝ) := -64*a^3*b^3 - 64*a^3*c^3 - 128*a^2*b^2*c^2 - 64*a*b*c*(a^3 + b^3 + c^3) - 64*b^3*c^3 + (a + b + c)^6
theorem exq11bb (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    64*(2*(a*b*c)^2+(a^3+b^3+c^3)*(a*b*c)+a^3*b^3+b^3*c^3+c^3*a^3) ≤ (a+b+c)^6 := by
  have g := cyclicGap Gexq11bb (by intros; unfold Gexq11bb; ring) (by
      intro x y z hx hy hz
      unfold Gexq11bb
      ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gexq11bb
      ring_nf; positivity) a b c ha hb hc
  unfold Gexq11bb at g
  linarith only [g]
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
theorem q11a (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a*b*c=1) :
    81*(1+a^2)*(1+b^2)*(1+c^2) ≤ 8*(a+b+c)^4 := by
  obtain ⟨x,hx,rfl⟩ := root3 a ha
  obtain ⟨y,hy,rfl⟩ := root3 b hb
  obtain ⟨z,hz,rfl⟩ := root3 c hc
  have j := rootprod x y z h
  have k := exq11aa x y z hx.le hy.le hz.le
  rw [j] at k
  have v : x^6*y^6*z^6=1 := by rw [← mul_pow,← mul_pow,j]; norm_num
  linarith only [k,v]
theorem q11b (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a*b*c=1) :
    64*(1+a^3)*(1+b^3)*(1+c^3) ≤ (a+b+c)^6 := by
  have k := exq11bb a b c ha.le hb.le hc.le
  rw [h] at k
  have v : a^3*b^3*c^3=1 := by rw [← mul_pow,← mul_pow,h]; norm_num
  linarith only [k,v]
end V2W

#print axioms V2W.exq11aa
#print axioms V2W.exq11bb
#print axioms V2W.q11a
#print axioms V2W.q11b
