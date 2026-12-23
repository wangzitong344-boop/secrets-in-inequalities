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
namespace V7APP6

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

private theorem reduce3 (F : ℝ → ℝ → ℝ → ℝ)
    (h : ∀ a b c s : ℝ, s=a+b+c →
      s^3*F a b c =
      (s^3-4*s*(a*b+b*c+c*a)+9*a*b*c)*F s 0 0 +
      4*(s*(a*b+b*c+c*a)-9*a*b*c)*F (s/2) (s/2) 0 +
      27*a*b*c*F (s/3) (s/3) (s/3))
    (f1 : ∀ t, 0 ≤ t → 0 ≤ F t 0 0)
    (f2 : ∀ t, 0 ≤ t → 0 ≤ F t t 0)
    (f3 : ∀ t, 0 ≤ t → 0 ≤ F t t t)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ F a b c := by
  rcases (show 0 ≤ a+b+c by positivity).eq_or_lt with h0 | hs
  · have ea : a=0 := by linarith
    have eb : b=0 := by linarith
    have ec : c=0 := by linarith
    rw [ea, eb, ec]
    exact f1 0 le_rfl
  have h1 : 0 ≤ (a+b+c)^3-4*(a+b+c)*(a*b+b*c+c*a)+9*a*b*c := by
    apply cyclicGap (fun a b c => (a+b+c)^3-4*(a+b+c)*(a*b+b*c+c*a)+9*a*b*c)
      _ _ _ a b c ha hb hc
    · intro a b c; ring
    · intro x y z hx hy hz; ring_nf; positivity
    · intro x y z hx hy hz; ring_nf; positivity
  have h2 : 0 ≤ (a+b+c)*(a*b+b*c+c*a)-9*a*b*c := by
    apply cyclicGap (fun a b c => (a+b+c)*(a*b+b*c+c*a)-9*a*b*c) _ _ _ a b c ha hb hc
    · intro a b c; ring
    · intro x y z hx hy hz; ring_nf; positivity
    · intro x y z hx hy hz; ring_nf; positivity
  rw [← mul_nonneg_iff_of_pos_left (show 0 < (a+b+c)^3 by positivity), h a b c _ rfl]
  exact add_nonneg (add_nonneg (mul_nonneg h1 (f1 _ hs.le))
    (mul_nonneg (mul_nonneg (by norm_num) h2) (f2 _ (by positivity))))
    (mul_nonneg (by positivity) (f3 _ (by positivity)))


theorem ex741 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a^3+b^3+c^3+a*b+b*c+c*a+1 ≥ 2*(a^2+b^2+c^2)+(-a+b+c)*(a-b+c)*(a+b-c) := by
  change (2*(a^2+b^2+c^2)+(-a+b+c)*(a-b+c)*(a+b-c)) ≤ (a^3+b^3+c^3+a*b+b*c+c*a+1)
  rw [← sub_nonneg]
  apply reduce3 (fun a b c => (a^3+b^3+c^3+a*b+b*c+c*a+1)-(2*(a^2+b^2+c^2)+(-a+b+c)*(a-b+c)*(a+b-c))) _ _ _ _ a b c ha hb hc
  · intro a b c s hs; subst s; ring
  · intro t ht
    convert (show (0:ℝ) ≤ (2*t+1)*(t-1)^2+t^2 by positivity) using 1
    ring
  · intro t ht
    convert (show (0:ℝ) ≤ (2*t+1)*(t-1)^2 by positivity) using 1
    ring
  · intro t ht
    convert (show (0:ℝ) ≤ (2*t+1)*(t-1)^2 by positivity) using 1
    ring

theorem ex741_note (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a^3+b^3+c^3+a*b+b*c+c*a+1 ≥ 2*(a^2+b^2+c^2)+(4*√6/9-1)*(-a+b+c)*(a-b+c)*(a+b-c)+(2-4*√6/9)*a*b*c := by
  change (2*(a^2+b^2+c^2)+(4*√6/9-1)*(-a+b+c)*(a-b+c)*(a+b-c)+(2-4*√6/9)*a*b*c) ≤ (a^3+b^3+c^3+a*b+b*c+c*a+1)
  rw [← sub_nonneg]
  apply reduce3 (fun a b c => (a^3+b^3+c^3+a*b+b*c+c*a+1)-(2*(a^2+b^2+c^2)+(4*√6/9-1)*(-a+b+c)*(a-b+c)*(a+b-c)+(2-4*√6/9)*a*b*c)) _ _ _ _ a b c ha hb hc
  · intro a b c s hs; subst s; ring
  · intro t ht
    convert (show (0:ℝ) ≤ (√6*t-3)^2*(2*√6*t+3)/27 by positivity) using 1
    have hr := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
    nlinarith only [congrArg (fun x : ℝ => x*t^2) hr,congrArg (fun x : ℝ => x*√6*t^3) hr]
  · intro t ht
    convert (show (0:ℝ) ≤ (2*t+1)*(t-1)^2 by positivity) using 1
    ring
  · intro t ht
    convert (show (0:ℝ) ≤ (2*t+1)*(t-1)^2 by positivity) using 1
    ring

theorem ex742 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a^2+b^2+c^2+√2*a*b*c+(1+√2)^2 ≥ (2+√2)*(a+b+c) := by
  change ((2+√2)*(a+b+c)) ≤ (a^2+b^2+c^2+√2*a*b*c+(1+√2)^2)
  rw [← sub_nonneg]
  apply reduce3 (fun a b c => (a^2+b^2+c^2+√2*a*b*c+(1+√2)^2)-((2+√2)*(a+b+c))) _ _ _ _ a b c ha hb hc
  · intro a b c s hs; subst s; ring
  · intro t ht
    convert (show (0:ℝ) ≤ (t-(2+√2)/2)^2+(3+2*√2)/2 by positivity) using 1
    have hr := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith only [hr,congrArg (fun x : ℝ => x*t) hr, congrArg (fun x : ℝ => x*t^2) hr]
  · intro t ht
    convert (show (0:ℝ) ≤ (2+√2-2*t)^2/2 by positivity) using 1
    have hr := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith only [hr,congrArg (fun x : ℝ => x*t) hr, congrArg (fun x : ℝ => x*t^2) hr]
  · intro t ht
    convert (show (0:ℝ) ≤ √2/2*(2*t+4+3*√2)*(t-1)^2 by positivity) using 1
    have hr := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith only [hr,congrArg (fun x : ℝ => x*t) hr, congrArg (fun x : ℝ => x*t^2) hr]

theorem ex743 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a^2+b^2+c^2+2*a*b*c+3 ≥ (a+1)*(b+1)*(c+1) := by
  change ((a+1)*(b+1)*(c+1)) ≤ (a^2+b^2+c^2+2*a*b*c+3)
  rw [← sub_nonneg]
  apply reduce3 (fun a b c => (a^2+b^2+c^2+2*a*b*c+3)-((a+1)*(b+1)*(c+1))) _ _ _ _ a b c ha hb hc
  · intro a b c s hs; subst s; ring
  · intro t ht
    convert (show (0:ℝ) ≤ (t-1/2)^2+7/4 by positivity) using 1
    ring
  · intro t ht
    convert (show (0:ℝ) ≤ (t-1)^2+1 by positivity) using 1
    ring
  · intro t ht
    convert (show (0:ℝ) ≤ (t+2)*(t-1)^2 by positivity) using 1
    ring

theorem ex744 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a^3+b^3+c^3+a*b+b*c+c*a+2 ≥ 2*a*b*c+a^2+b^2+c^2+a+b+c := by
  change (2*a*b*c+a^2+b^2+c^2+a+b+c) ≤ (a^3+b^3+c^3+a*b+b*c+c*a+2)
  rw [← sub_nonneg]
  apply reduce3 (fun a b c => (a^3+b^3+c^3+a*b+b*c+c*a+2)-(2*a*b*c+a^2+b^2+c^2+a+b+c)) _ _ _ _ a b c ha hb hc
  · intro a b c s hs; subst s; ring
  · intro t ht
    convert (show (0:ℝ) ≤ (t+1)*(t-1)^2+1 by positivity) using 1
    ring
  · intro t ht
    convert (show (0:ℝ) ≤ 2*(t+1)*(t-1)^2+t^2 by positivity) using 1
    ring
  · intro t ht
    convert (show (0:ℝ) ≤ (t+2)*(t-1)^2 by positivity) using 1
    ring

end V7APP6

#print axioms V7APP6.ex741
#print axioms V7APP6.ex741_note
#print axioms V7APP6.ex742
#print axioms V7APP6.ex743
#print axioms V7APP6.ex744
