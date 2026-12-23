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
namespace V2I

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

private noncomputable def Gauxq2 (a b c : ℝ) := (a + b + c)*(a^3 + 9*a*b*c + b^3 + c^3) - 4*(a*b + a*c + b*c)^2
theorem auxq2 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    4*(a*b+b*c+c*a)^2 ≤ (a^3+b^3+c^3+9*(a*b*c))*(a+b+c) := by
  have g := cyclicGap Gauxq2 (by intros; unfold Gauxq2; ring) (by
      intro x y z hx hy hz
      unfold Gauxq2
      ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gauxq2
      ring_nf; positivity) a b c ha hb hc
  unfold Gauxq2 at g
  linarith only [g]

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

private noncomputable def Gex213 (a b c : ℝ) := a^4*b*c + a^3*b^3 - 4*a^3*b*c^2 + a^3*c^3 - 4*a^2*b^3*c + 6*a^2*b^2*c^2 + a*b^4*c - 4*a*b^2*c^3 + a*b*c^4 + b^3*c^3
private theorem ex213aux (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    0 ≤ a^4*b*c + a^3*b^3 - 4*a^3*b*c^2 + a^3*c^3 - 4*a^2*b^3*c + 6*a^2*b^2*c^2 + a*b^4*c - 4*a*b^2*c^3 + a*b*c^4 + b^3*c^3 := by
  have g := cyclicGap Gex213 (by intros; unfold Gex213; ring) (by
      intro x y z hx hy hz
      unfold Gex213
      ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gex213
      ring_nf; positivity) a b c ha hb hc
  unfold Gex213 at g
  linarith only [g]

theorem ex213 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a*b*c=1) :
    4*((a+b+c)-1) ≤ ((a+b)*(b+c)*(c+a)) := by
  have aux (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
      4*(((a/b)+(b/c)+(c/a))-1) ≤ (((a/b)+(b/c))*((b/c)+(c/a))*((c/a)+(a/b))) := by
    have k := ex213aux a b c ha.le hb.le hc.le
    have g : 0 ≤ ((((a/b)+(b/c))*((b/c)+(c/a))*((c/a)+(a/b))))-(4*(((a/b)+(b/c)+(c/a))-1)) := by
      field_simp
      try rw [le_div_iff₀ (by positivity)]
      linarith only [mul_nonneg k (show 0 ≤ a*b*c by positivity)]
    exact sub_nonneg.mp g
  have v := aux (a*b) b 1 (by positivity) hb (by norm_num)
  have j : 1/(a*b)=c := (div_eq_iff (by positivity : (a*b)≠0)).mpr (by linarith)
  rw [mul_div_cancel_right₀ _ hb.ne', div_one, j] at v
  exact v
theorem q2 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a*b*c=1) :
    4*(a*b+b*c+c*a) ≤ a^3+b^3+c^3+9 := by
  have h1 : 3≤a+b+c := by
    have v := ex211 a b c ha.le hb.le hc.le
    rw [h] at v
    by_contra! h'
    have k := mul_pos (sub_pos.mpr h') (show 0<(a+b+c)^2+3*(a+b+c)+9 by positivity)
    linarith
  rcases le_total (a+b+c) (a*b+b*c+c*a) with l | l
  · have t := auxq2 a b c ha.le hb.le hc.le
    rw [h] at t
    apply le_of_mul_le_mul_left _ (show 0<a+b+c by positivity)
    linarith only [t,mul_le_mul_of_nonneg_left l (show 0≤a*b+b*c+c*a by positivity)]
  · have m : 0 ≤ (a+b+c-3)*(a+b+c-2)*(a+b+c+2) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith only [l,m,h,mul_le_mul_of_nonneg_left l (show 0≤a+b+c by positivity)]

theorem ex215 (n : ℕ) (hn : 0<n) (a : Fin n → ℝ) :
    (2/√(n:ℝ))*(∑ i, |a i|) ≤ (∑ i, (a i)^2) + (1:ℝ) := by
  have H : 0 < (n:ℝ) := by positivity
  have h : 0 ≤ ∑ i, ((a i)^2 - 2/√(n:ℝ)*|a i| + 1/(n:ℝ)) := by
    apply Finset.sum_nonneg
    intro i _
    have k := sq_nonneg (√(n:ℝ)*|a i|-1)
    rw [sub_sq, mul_pow, sq_abs, Real.sq_sqrt H.le] at k
    apply le_of_mul_le_mul_left _ H
    rw [mul_add,mul_sub,←mul_assoc,show (n:ℝ)*(2/√(n:ℝ))=2*√(n:ℝ) by
      field_simp
      nlinarith [Real.sq_sqrt H.le],mul_one_div,div_self H.ne']
    linarith only [k]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div, div_self H.ne'] at h
  linarith only [h]

theorem q4 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a^2+b^2+c^2=3) :
    7*(a*b+b*c+c*a) ≤ 12+9*a*b*c := by
  have hs : 0 ≤ (a+b+c-3)^2*(2*(a+b+c)+5) := by positivity
  linarith only [hs, ex252 a b c ha hb hc, h, congrArg (fun u : ℝ => (a+b+c)*u) h]

theorem q5 (a b c k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (h : a*b+b*c+c*a=3) (hk : 0<k) :
    min (3+k) (2*√3) ≤ a+b+c+k*a*b*c := by
  have h3 := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have hp := Real.sqrt_nonneg 3
  have hm : 3≤a+b+c := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]
  have hs : 12*(a+b+c)-(a+b+c)^3 ≤ 9*(a*b*c) := by
    linarith only [ex252 a b c ha hb hc, congrArg (fun u : ℝ => (a+b+c)*u) h]
  have hr : 0 ≤ a*b*c := by positivity
  apply min_le_iff.mpr
  rcases le_total (2*√3) (a+b+c) with l|l
  · right
    linarith [mul_nonneg hk.le hr]
  have g : (2*√3-(a+b+c))*(3*(2*√3+3)) ≤ 9*(a*b*c) := by
    have v : 3*(2*√3+3) ≤ (a+b+c)*(2*√3+(a+b+c)) :=
      mul_le_mul hm (by linarith) (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left v (sub_nonneg.mpr l),hs,
      congrArg (fun u : ℝ => (a+b+c)*u) h3]
  have j : 0 ≤ 2*√3-3 := by linarith
  have w : 2*√3-(a+b+c) ≤ (2*√3-3)*(a*b*c) := by
    linarith only [mul_le_mul_of_nonneg_left g j,congrArg (fun u : ℝ => (2*√3-(a+b+c))*u) h3]
  rcases le_total (2*√3-3) k with u|u
  · right
    linarith only [w,mul_le_mul_of_nonneg_right u hr]
  left
  rcases le_total (a*b*c) 1 with m|m
  · linarith only [w,mul_le_mul_of_nonneg_right u (sub_nonneg.mpr m)]
  linarith only [hm,mul_le_mul_of_nonneg_left m hk.le]

end V2I

#print axioms V2I.auxq2
#print axioms V2I.ex213
#print axioms V2I.q2
#print axioms V2I.ex215
#print axioms V2I.q4
#print axioms V2I.q5
