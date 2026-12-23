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
namespace V2M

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

private theorem paired (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b)
    (hbc : 0<b+c) (hca : 0<c+a) :
    0<a*b+b*c+c*a ∧ 0<a^2+b*c ∧ 0<2*a^2+b*c ∧ 0<a^2+b^2 ∧ 0<a^3+b^3 ∧
    0<a^2-a*b+b^2 ∧ 0<2*a^2-a*b+2*b^2 ∧ 0<a^2+b^2+c^2 ∧ 0<a^3+b^3+c^3 := by
  have h : 0 < a^2+b^2 := by
    rcases ha.eq_or_lt with h|h
    · have j : 0<b := by linarith
      positivity
    positivity
  have g : 0 < a^3+b^3 := by
    rcases ha.eq_or_lt with h|h
    · have j : 0<b := by linarith
      positivity
    positivity
  have h1 : 0 < a*b+b*c+c*a := by
    rcases ha.eq_or_lt with l|l
    · have j : 0<b := by linarith
      have i : 0<c := by linarith
      positivity
    nlinarith [mul_pos l hbc, mul_nonneg hb hc]
  have h2 : 0 < a^2+b*c := by
    rcases ha.eq_or_lt with l|l
    · have j : 0<b := by linarith
      have i : 0<c := by linarith
      positivity
    positivity
  exact ⟨h1,h2,by nlinarith [sq_nonneg a],h,g,by nlinarith [sq_nonneg (a-b)],
    by nlinarith [sq_nonneg (a-b)],by positivity,by positivity⟩

private noncomputable def Gex228 (a b c : ℝ) := (a + b + c)^4*(a*b + a*c + b*c) - 8*(a^2 + b^2 + c^2)*(a^2*b^2 + a^2*c^2 + b^2*c^2)
private theorem ex228 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    8*(a^2+b^2+c^2)*(a^2*b^2+b^2*c^2+c^2*a^2) ≤ (a*b+b*c+c*a)*(a+b+c)^4 := by
  have g := cyclicGap Gex228 (by intros; unfold Gex228; ring) (by intros; unfold Gex228; ring_nf; positivity)
    (by intros; unfold Gex228; ring_nf; positivity) a b c ha hb hc
  unfold Gex228 at g
  linarith only [g]
theorem ex228_full (a b c k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hs : a+b+c=1)
    (hq : 0<a*b+b*c+c*a) (h1 : 1≤k) (h2 : k≤2) :
    (2:ℝ)^(3*(k-1)) ≤ (a*b+b*c+c*a)/((a^k+b^k+c^k)*(a^k*b^k+b^k*c^k+c^k*a^k)) := by
  have h0 : k ≠ 0 := by linarith
  have term (x : ℝ) (hx : 0 ≤ x) : x^k ≤ (2-k)*x+(k-1)*x^2 := by
    rcases hx.eq_or_lt with h|h
    · rw [←h,Real.zero_rpow h0]; norm_num
    have e := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr h2)
      (sub_nonneg.mpr h1) hx (sq_nonneg x) (by ring)
    rw [← Real.rpow_natCast_mul hx 2, ←Real.rpow_add h] at e
    norm_num at e
    rwa [show 2-k+2*(k-1)=k by ring] at e
  have m (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
      (8:ℝ)^k*x^k*y^k*z^k ≤ (2-k)*(8*x*y*z)+(k-1)*(8*x*y*z)^2 := by
    have e := term (8*x*y*z) (by positivity)
    rw [Real.mul_rpow (by positivity) hz,Real.mul_rpow (by positivity) hy,
      Real.mul_rpow (by norm_num) hx] at e
    exact e
  have hp : 0<a^k*b^k+b^k*c^k+c^k*a^k := by
    rw [←Real.mul_rpow ha hb,←Real.mul_rpow hb hc,←Real.mul_rpow hc ha]
    have u : 0<a*b ∨ 0<b*c ∨ 0<c*a := by by_contra! g; linarith
    rcases u with u|u|u <;> positivity
  have hu : 0<a^k+b^k+c^k := by
    have u : 0<a ∨ 0<b ∨ 0<c := by by_contra! g; linarith
    rcases u with u|u|u <;> positivity
  rw [le_div_iff₀ (mul_pos hu hp)]
  have eq : (8:ℝ)^k = 8*(2:ℝ)^(3*(k-1)) := by
    calc
      _ = ((2:ℝ)^3)^k := by norm_num
      _ = (2:ℝ)^((3:ℕ)*k) := (Real.rpow_natCast_mul (by norm_num) 3 k).symm
      _ = (2:ℝ)^((3:ℕ):ℝ)*(2:ℝ)^(3*(k-1)) := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 1
        push_cast
        ring
      _ = _ := by rw [Real.rpow_natCast]; norm_num
  have t := ex228 a b c ha hb hc
  rw [hs,one_pow,mul_one] at t
  have p := mul_le_mul_of_nonneg_left t (sub_nonneg.mpr h1)
  have j := congrArg (fun u : ℝ => (2-k)*u*(a*b+b*c+c*a)) hs
  have total : (8:ℝ)^k*((a^k+b^k+c^k)*(a^k*b^k+b^k*c^k+c^k*a^k)) ≤ 8*(a*b+b*c+c*a) := by
    linear_combination 8*p + 8*j + m a a b ha ha hb + 3 * m a b c ha hb hc + m a c a ha hc ha + m b a b hb ha hb + m b b c hb hb hc + m c b c hc hb hc + m c c a hc hc ha
  rw [eq] at total
  linarith only [total]

end V2M

#print axioms V2M.ex228_full
