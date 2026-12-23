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
namespace V2X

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


private noncomputable def Gex236p (a b c : ℝ) := a^12 + 15*a^4*b^4*c^4 - 6*a^2*b^2*c^2*(a^3*b^3 + a^3*c^3 + b^3*c^3) + b^12 + c^12
theorem ex236p (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    6*(a^3*b^3+b^3*c^3+c^3*a^3)*(a*b*c)^2 ≤ a^12+b^12+c^12+15*(a*b*c)^4 := by
  have g := cyclicGap Gex236p (by intros; unfold Gex236p; ring) (by
      intro x y z hx hy hz
      unfold Gex236p
      ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gex236p
      ring_nf; positivity) a b c ha hb hc
  unfold Gex236p at g
  linarith only [g]

private noncomputable def Gex236q (a b c : ℝ) := a^3*b^3 + a^3*c^3 - 3*a^2*b^2*c^2 + b^3*c^3
theorem ex236q (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    3*(a*b*c)^2 ≤ a^3*b^3+b^3*c^3+c^3*a^3 := by
  have g := cyclicGap Gex236q (by intros; unfold Gex236q; ring) (by
      intro x y z hx hy hz
      unfold Gex236q
      ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gex236q
      ring_nf; positivity) a b c ha hb hc
  unfold Gex236q at g
  linarith only [g]
private theorem root3 (a : ℝ) (ha : 0<a) : ∃ x : ℝ, 0<x ∧ x^3=a := by
  refine ⟨a ^ (1/3:ℝ), by positivity, ?_⟩
  rw [← Real.rpow_mul_natCast ha.le]
  norm_num
private noncomputable def G (a b c d : ℝ) := a^4+b^4+c^4+d^4+20-6*(a*b*c+b*c*d+c*d*a+d*a*b)
private theorem easy (x d : ℝ) (hx : 0<x) (hd : d≤1) (h : x^3*d=1) :
    6*(x^3+3*d*x^2) ≤ 3*x^4+d^4+20 := by
  have hx3 : 1≤x^3 := by linarith only [h, mul_le_mul_of_nonneg_left hd (pow_nonneg hx.le 3)]
  have hx1 : 1≤x := by
    by_contra! g
    have m := pow_lt_pow_left₀ g hx.le (show (3:ℕ)≠0 by decide)
    norm_num at m
    linarith
  have hd' : d=1/x^3 := by rw [eq_div_iff (by positivity)]; linarith
  rw [hd']
  apply sub_nonneg.mp
  have id : 3*x^4+(1/x^3)^4+20 - 6*(x^3+3*(1/x^3)*x^2) = ((3*x^4+20-6*x^3)*x^12+1-18*x^11)/x^12 := by field_simp; ring
  rw [id]
  apply div_nonneg _ (by positivity)
  obtain ⟨u,hu,hu'⟩ : ∃ u : ℝ, 0≤u ∧ x=1+u := ⟨x-1,by linarith,by ring⟩
  rw [hu']
  ring_nf
  positivity
private theorem aux (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a*b*c*d=1) (hd : d≤1) :
    0≤G a b c d := by
  obtain ⟨x,hx,rfl⟩ := root3 a ha
  obtain ⟨y,hy,rfl⟩ := root3 b hb
  obtain ⟨z,hz,rfl⟩ := root3 c hc
  let t := x*y*z
  have ht : 0<t := by unfold t; positivity
  have he : t^3 = x^3*y^3*z^3 := by unfold t; ring
  have e : t^3*d=1 := by rw [he,h]
  have h1 : 1≤t^3 := by linarith only [e,mul_le_mul_of_nonneg_left hd (pow_nonneg ht.le 3)]
  have h2 : d≤t^2 := by
    apply hd.trans
    by_contra! g
    have h3 : t<1 := by nlinarith only [g]
    nlinarith only [h1,h3,mul_lt_mul_of_pos_right g ht]
  have j := ex236p x y z hx.le hy.le hz.le
  have k := ex236q x y z hx.le hy.le hz.le
  have m := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr k)
  have l := easy t d ht hd e
  unfold t at m l
  unfold G
  linarith only [j,m,l]
theorem ex236 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (h : a*b*c*d=1) :
    6*(a*b*c+b*c*d+c*d*a+d*a*b) ≤ a^4+b^4+c^4+d^4+20 := by
  apply sub_nonneg.mp
  change 0≤G a b c d
  have rot (x y z w : ℝ) : G x y z w = G y z w x := by unfold G; ring
  rcases le_or_gt d 1 with e|e
  · exact aux _ _ _ _ ha hb hc h e
  rw [rot]
  rcases le_or_gt a 1 with f|f
  · exact aux _ _ _ _ hb hc hd (by linarith only [h]) f
  rw [rot]
  rcases le_or_gt b 1 with g|g
  · exact aux _ _ _ _ hc hd ha (by linarith only [h]) g
  rw [rot]
  apply aux _ _ _ _ hd ha hb (by linarith only [h])
  by_contra! j
  exact (lt_irrefl (1:ℝ)) ((one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le
    (one_lt_mul_of_lt_of_le f g.le) j.le) e.le).trans_le h.le)
end V2X

#print axioms V2X.ex236p
#print axioms V2X.ex236q
#print axioms V2X.ex236
