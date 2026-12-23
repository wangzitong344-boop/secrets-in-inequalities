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
namespace V2J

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

private noncomputable def Gex211 (a b c : ℝ) := -27*a*b*c + (a + b + c)^3
private theorem ex211 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    27*(a*b*c) ≤ (a+b+c)^3 := by
  have g := cyclicGap Gex211 (by intros; unfold Gex211; ring) (by intros; unfold Gex211; ring_nf; positivity)
    (by intros; unfold Gex211; ring_nf; positivity) a b c ha hb hc
  unfold Gex211 at g
  linarith only [g]

private noncomputable def Gex252 (a b c : ℝ) := a^3 + 3*a*b*c - a*b*(a + b) - a*c*(a + c) + b^3 - b*c*(b + c) + c^3
private theorem ex252 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    (a*b*(a+b) + b*c*(b+c) + c*a*(c+a)) ≤ (a^3+b^3+c^3)+3*(a*b*c) := by
  have g := cyclicGap Gex252 (by intros; unfold Gex252; ring) (by intros; unfold Gex252; ring_nf; positivity)
    (by intros; unfold Gex252; ring_nf; positivity) a b c ha hb hc
  unfold Gex252 at g
  linarith only [g]
theorem ex223 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h : a*b+b*c+c*a+6*a*b*c=9) : 6 ≤ a+b+c+3*a*b*c := by
  set q := a*b+b*c+c*a with hq
  set s := a+b+c with hs
  have hq0 : 0≤q := by rw [hq]; positivity
  have hq3 : 3≤q := by
    by_contra! l
    have hr : 1 < a*b*c := by linarith
    have j : 0 < (3-q)*(9+3*q+q^2) := mul_pos (sub_pos.mpr l) (by positivity)
    have t := ex211 (a*b) (b*c) (c*a) (by positivity) (by positivity) (by positivity)
    rw [←hq] at t
    linarith only [j, t, mul_self_lt_mul_self (by norm_num) hr]
  have hq9 : q≤9 := by linarith [show 0≤a*b*c by positivity]
  have hsq : 3*q≤s^2 := by
    rw [hs,hq]
    linarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  have r : 0 ≤ s^3-4*s*q+9*(a*b*c) := by
    rw [hs,hq]
    linarith only [ex252 a b c ha hb hc]
  by_contra! l
  have j : 2*s < q+3 := by linarith
  have h0 : 0≤s := by rw [hs]; positivity
  have p : 0 < (q+3-2*s)*((q+3)^2+(q+3)*(2*s)+(2*s)^2-16*q) :=
    mul_pos (sub_pos.mpr j) (by nlinarith [mul_le_mul_of_nonneg_left j.le h0, sq_nonneg (q+3-2*s)])
  linarith only [p,h,r,mul_nonneg (mul_nonneg (sub_nonneg.mpr hq3)
    (sub_nonneg.mpr hq9)) (show 0≤q+5 by positivity)]

theorem ex218 {n : ℕ} (hn : 0<n) (a : Fin n → ℝ) (ha : ∀ i, 0≤a i)
    (h : ∑ i, a i = 1) : (∑ i, (a i)^4*(1-a i)) ≤ 1/12 := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ a hne
  have aux (u v : ℝ) (hu : 0 ≤ u) (huv : u≤v) (hv : v≤1/2) :
      u^4*(1-u) ≤ u*(v^3*(1-v)) := by
    have g : 0≤v := hu.trans huv
    have f : 0 ≤ v^3*(v-u) := mul_nonneg (by positivity) (sub_nonneg.mpr huv)
    have k : 0 ≤ (v-u)*(v^2+u*v+u^2)*(1-v-u) := mul_nonneg
      (mul_nonneg (sub_nonneg.mpr huv) (by positivity)) (by linarith)
    have j : u^3*(1-u) ≤ v^3*(1-v) := by
      linarith only [k,mul_nonneg (sub_nonneg.mpr huv)
        (show 0≤u*(v^2+u*v) by positivity)]
    linarith only [mul_le_mul_of_nonneg_left j hu]
  rcases le_total (a m) (1/2) with l|l
  · have t := Finset.sum_le_sum (s := Finset.univ) (fun i hi =>
      aux (a i) (1/2) (ha i) ((hm i hi).trans l) le_rfl)
    rw [← Finset.sum_mul, h] at t
    linarith
  have t : ∑ i ∈ Finset.univ.erase m, a i = 1-a m := by
    linarith only [Finset.sum_erase_add _ a (Finset.mem_univ m), h]
  have k := Finset.sum_le_sum (s := Finset.univ.erase m) (fun i hi =>
    aux (a i) (1-a m) (ha i) (by
      rw [← t]
      exact Finset.single_le_sum (fun j _ => ha j) hi) (by linarith))
  rw [← Finset.sum_mul, t] at k
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ m)]
  linarith only [k, sq_nonneg (6*a m*(1-a m)-1)]

end V2J

#print axioms V2J.ex223
#print axioms V2J.ex218
