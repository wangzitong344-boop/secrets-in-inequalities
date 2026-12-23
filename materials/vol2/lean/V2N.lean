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
namespace V2N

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

private noncomputable def G (p a b c : ℝ) :=
  (p+1)^2*(a*b+b*c+c*a)*((p*a+b)^2*(p*b+c)^2+(p*b+c)^2*(p*c+a)^2+
  (p*c+a)^2*(p*a+b)^2)-9*((p*a+b)*(p*b+c)*(p*c+a))^2

theorem ex2512 (p a b c : ℝ) (hp : 2≤p) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hq : 0<a*b+b*c+c*a) :
    9/((p+1)^2*(a*b+b*c+c*a)) ≤ 1/(p*a+b)^2+1/(p*b+c)^2+1/(p*c+a)^2 := by
  have hp0 : 0<p := by linarith
  have pair (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (h : 0<x*y+y*z+z*x) : 0<p*x+y := by
    rcases hx.eq_or_lt with u|u
    · rcases hy.eq_or_lt with v|v
      · simp [←u,←v] at h
      positivity
    positivity
  have p1 := pair a b c ha hb hq
  have p2 := pair b c a hb hc (by linarith)
  have p3 := pair c a b hc ha (by linarith)
  have m : 0 ≤ G p a b c := by
    obtain ⟨t,ht,hp'⟩ : ∃ t : ℝ, 0≤t ∧ p=2+t := ⟨p-2,by linarith,by ring⟩
    rw [hp']
    apply cyclicGap (G (2+t)) _ _ _ a b c ha hb hc
    · intros; unfold G; ring
    · intro x y z hx hy hz
      unfold G
      rcases le_total x y with u|u
      · obtain ⟨v,hv,j⟩ : ∃ v : ℝ, 0≤v ∧ y=x+v := ⟨y-x,by linarith,by ring⟩
        rw [j]
        ring_nf
        positivity
      · obtain ⟨v,hv,j⟩ : ∃ v : ℝ, 0≤v ∧ x=y+v := ⟨x-y,by linarith,by ring⟩
        rw [j]
        ring_nf
        positivity
    · intros; unfold G; ring_nf; positivity
  unfold G at m
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [m]

end V2N

#print axioms V2N.ex2512
