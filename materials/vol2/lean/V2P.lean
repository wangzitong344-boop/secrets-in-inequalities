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
namespace V2P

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

private noncomputable def Gq7 (a b c : ℝ) := a^4*c^2 + 15*a^3*b^2*c - 16*a^3*b*c^2 + a^2*b^4 - 16*a^2*b^3*c + 15*a^2*b*c^3 + 15*a*b^3*c^2 - 16*a*b^2*c^3 + b^2*c^4
private theorem q7aux (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    0 ≤ a^4*c^2 + 15*a^3*b^2*c - 16*a^3*b*c^2 + a^2*b^4 - 16*a^2*b^3*c + 15*a^2*b*c^3 + 15*a*b^3*c^2 - 16*a*b^2*c^3 + b^2*c^4 := by
  have g := cyclicGap Gq7 (by intros; unfold Gq7; ring) (by
      intro x y z hx hy hz
      unfold Gq7
      ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gq7
      rcases le_total x y with s|s
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ y = x+k from ⟨y-x, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        rcases le_total x z with s|s
        · obtain ⟨d8, ed8⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ z = x+k from ⟨z-x, sub_nonneg.mpr s, by ring⟩)
          rw [ed8.2]
          have hd8 := ed8.1
          ring_nf; positivity
        · obtain ⟨d8, ed8⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ x = z+k from ⟨x-z, sub_nonneg.mpr s, by ring⟩)
          rw [ed8.2]
          have hd8 := ed8.1
          ring_nf; positivity
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ x = y+k from ⟨x-y, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        rcases le_total y z with s|s
        · obtain ⟨d8, ed8⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ z = y+k from ⟨z-y, sub_nonneg.mpr s, by ring⟩)
          rw [ed8.2]
          have hd8 := ed8.1
          rcases le_total d6 d8 with s|s
          · obtain ⟨d10, ed10⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d8 = d6+k from ⟨d8-d6, sub_nonneg.mpr s, by ring⟩)
            rw [ed10.2]
            have hd10 := ed10.1
            ring_nf; positivity
          · obtain ⟨d10, ed10⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d6 = d8+k from ⟨d6-d8, sub_nonneg.mpr s, by ring⟩)
            rw [ed10.2]
            have hd10 := ed10.1
            rcases le_total d10 y with s|s
            · obtain ⟨d12, ed12⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ y = d10+k from ⟨y-d10, sub_nonneg.mpr s, by ring⟩)
              rw [ed12.2]
              have hd12 := ed12.1
              rcases le_total d10 d8 with s|s
              · obtain ⟨d14, ed14⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d8 = d10+k from ⟨d8-d10, sub_nonneg.mpr s, by ring⟩)
                rw [ed14.2]
                have hd14 := ed14.1
                ring_nf; positivity
              · obtain ⟨d14, ed14⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d10 = d8+k from ⟨d10-d8, sub_nonneg.mpr s, by ring⟩)
                rw [ed14.2]
                have hd14 := ed14.1
                ring_nf; positivity
            · obtain ⟨d12, ed12⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d10 = y+k from ⟨d10-y, sub_nonneg.mpr s, by ring⟩)
              rw [ed12.2]
              have hd12 := ed12.1
              ring_nf; positivity
        · obtain ⟨d8, ed8⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ y = z+k from ⟨y-z, sub_nonneg.mpr s, by ring⟩)
          rw [ed8.2]
          have hd8 := ed8.1
          rcases le_total d6 z with s|s
          · obtain ⟨d10, ed10⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ z = d6+k from ⟨z-d6, sub_nonneg.mpr s, by ring⟩)
            rw [ed10.2]
            have hd10 := ed10.1
            ring_nf; positivity
          · obtain ⟨d10, ed10⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d6 = z+k from ⟨d6-z, sub_nonneg.mpr s, by ring⟩)
            rw [ed10.2]
            have hd10 := ed10.1
            ring_nf; positivity) a b c ha hb hc
  unfold Gq7 at g
  linarith only [g]

theorem q7 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a*b*c=1) :
    16*(a+b+c) ≤ (a^2+b^2+c^2)+15*(a*b+b*c+c*a) := by
  have aux (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
      16*((a/b)+(b/c)+(c/a)) ≤ ((a/b)^2+(b/c)^2+(c/a)^2)+15*((a/b)*(b/c)+(b/c)*(c/a)+(c/a)*(a/b)) := by
    have k := q7aux a b c ha.le hb.le hc.le
    have e : (((a/b)^2+(b/c)^2+(c/a)^2)+15*((a/b)*(b/c)+(b/c)*(c/a)+(c/a)*(a/b)))-(16*((a/b)+(b/c)+(c/a))) = (a^4*c^2 + 15*a^3*b^2*c - 16*a^3*b*c^2 + a^2*b^4 - 16*a^2*b^3*c + 15*a^2*b*c^3 + 15*a*b^3*c^2 - 16*a*b^2*c^3 + b^2*c^4)/(a*b*c)^2 := by
      field_simp
      ring
    exact sub_nonneg.mp (e.symm ▸ (div_nonneg k (sq_nonneg (a*b*c))))
  have v := aux (a*b) b 1 (by positivity) hb (by norm_num)
  have j : 1/(a*b)=c := (div_eq_iff (by positivity : (a*b)≠0)).mpr (by linarith)
  rw [mul_div_cancel_right₀ _ hb.ne', div_one, j] at v
  exact v

private noncomputable def Gq24 (a b c : ℝ) := a^4*b*c + a^3*b^3 + 8*a^3*b^2*c - 11*a^3*b*c^2 + a^3*c^3 - 11*a^2*b^3*c + 3*a^2*b^2*c^2 + 8*a^2*b*c^3 + a*b^4*c + 8*a*b^3*c^2 - 11*a*b^2*c^3 + a*b*c^4 + b^3*c^3
private theorem q24aux (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    0 ≤ a^4*b*c + a^3*b^3 + 8*a^3*b^2*c - 11*a^3*b*c^2 + a^3*c^3 - 11*a^2*b^3*c + 3*a^2*b^2*c^2 + 8*a^2*b*c^3 + a*b^4*c + 8*a*b^3*c^2 - 11*a*b^2*c^3 + a*b*c^4 + b^3*c^3 := by
  have g := cyclicGap Gq24 (by intros; unfold Gq24; ring) (by
      intro x y z hx hy hz
      unfold Gq24
      ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gq24
      rcases le_total x y with s|s
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ y = x+k from ⟨y-x, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        rcases le_total x z with s|s
        · obtain ⟨d8, ed8⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ z = x+k from ⟨z-x, sub_nonneg.mpr s, by ring⟩)
          rw [ed8.2]
          have hd8 := ed8.1
          ring_nf; positivity
        · obtain ⟨d8, ed8⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ x = z+k from ⟨x-z, sub_nonneg.mpr s, by ring⟩)
          rw [ed8.2]
          have hd8 := ed8.1
          ring_nf; positivity
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ x = y+k from ⟨x-y, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        rcases le_total y z with s|s
        · obtain ⟨d8, ed8⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ z = y+k from ⟨z-y, sub_nonneg.mpr s, by ring⟩)
          rw [ed8.2]
          have hd8 := ed8.1
          rcases le_total d6 y with s|s
          · obtain ⟨d10, ed10⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ y = d6+k from ⟨y-d6, sub_nonneg.mpr s, by ring⟩)
            rw [ed10.2]
            have hd10 := ed10.1
            ring_nf; positivity
          · obtain ⟨d10, ed10⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d6 = y+k from ⟨d6-y, sub_nonneg.mpr s, by ring⟩)
            rw [ed10.2]
            have hd10 := ed10.1
            rcases le_total d10 y with s|s
            · obtain ⟨d12, ed12⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ y = d10+k from ⟨y-d10, sub_nonneg.mpr s, by ring⟩)
              rw [ed12.2]
              have hd12 := ed12.1
              ring_nf; positivity
            · obtain ⟨d12, ed12⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d10 = y+k from ⟨d10-y, sub_nonneg.mpr s, by ring⟩)
              rw [ed12.2]
              have hd12 := ed12.1
              ring_nf; positivity
        · obtain ⟨d8, ed8⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ y = z+k from ⟨y-z, sub_nonneg.mpr s, by ring⟩)
          rw [ed8.2]
          have hd8 := ed8.1
          rcases le_total d6 z with s|s
          · obtain ⟨d10, ed10⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ z = d6+k from ⟨z-d6, sub_nonneg.mpr s, by ring⟩)
            rw [ed10.2]
            have hd10 := ed10.1
            ring_nf; positivity
          · obtain ⟨d10, ed10⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d6 = z+k from ⟨d6-z, sub_nonneg.mpr s, by ring⟩)
            rw [ed10.2]
            have hd10 := ed10.1
            rcases le_total d10 z with s|s
            · obtain ⟨d12, ed12⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ z = d10+k from ⟨z-d10, sub_nonneg.mpr s, by ring⟩)
              rw [ed12.2]
              have hd12 := ed12.1
              rcases le_total d10 d8 with s|s
              · obtain ⟨d14, ed14⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d8 = d10+k from ⟨d8-d10, sub_nonneg.mpr s, by ring⟩)
                rw [ed14.2]
                have hd14 := ed14.1
                ring_nf; positivity
              · obtain ⟨d14, ed14⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d10 = d8+k from ⟨d10-d8, sub_nonneg.mpr s, by ring⟩)
                rw [ed14.2]
                have hd14 := ed14.1
                rcases le_total d14 d8 with s|s
                · obtain ⟨d16, ed16⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d8 = d14+k from ⟨d8-d14, sub_nonneg.mpr s, by ring⟩)
                  rw [ed16.2]
                  have hd16 := ed16.1
                  ring_nf; positivity
                · obtain ⟨d16, ed16⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d14 = d8+k from ⟨d14-d8, sub_nonneg.mpr s, by ring⟩)
                  rw [ed16.2]
                  have hd16 := ed16.1
                  ring_nf; positivity
            · obtain ⟨d12, ed12⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d10 = z+k from ⟨d10-z, sub_nonneg.mpr s, by ring⟩)
              rw [ed12.2]
              have hd12 := ed12.1
              rcases le_total d8 z with s|s
              · obtain ⟨d14, ed14⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ z = d8+k from ⟨z-d8, sub_nonneg.mpr s, by ring⟩)
                rw [ed14.2]
                have hd14 := ed14.1
                rcases le_total d12 d8 with s|s
                · obtain ⟨d16, ed16⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d8 = d12+k from ⟨d8-d12, sub_nonneg.mpr s, by ring⟩)
                  rw [ed16.2]
                  have hd16 := ed16.1
                  rcases le_total d16 d14 with s|s
                  · obtain ⟨d18, ed18⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d14 = d16+k from ⟨d14-d16, sub_nonneg.mpr s, by ring⟩)
                    rw [ed18.2]
                    have hd18 := ed18.1
                    ring_nf; positivity
                  · obtain ⟨d18, ed18⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d16 = d14+k from ⟨d16-d14, sub_nonneg.mpr s, by ring⟩)
                    rw [ed18.2]
                    have hd18 := ed18.1
                    ring_nf; positivity
                · obtain ⟨d16, ed16⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d12 = d8+k from ⟨d12-d8, sub_nonneg.mpr s, by ring⟩)
                  rw [ed16.2]
                  have hd16 := ed16.1
                  ring_nf; positivity
              · obtain ⟨d14, ed14⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d8 = z+k from ⟨d8-z, sub_nonneg.mpr s, by ring⟩)
                rw [ed14.2]
                have hd14 := ed14.1
                ring_nf; positivity) a b c ha hb hc
  unfold Gq24 at g
  linarith only [g]

theorem q24 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a*b*c=1) :
    11*(a+b+c) ≤ (8+(a+b+c))*(a*b+b*c+c*a) := by
  have aux (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
      11*((a/b)+(b/c)+(c/a)) ≤ (8+((a/b)+(b/c)+(c/a)))*((a/b)*(b/c)+(b/c)*(c/a)+(c/a)*(a/b)) := by
    have k := q24aux a b c ha.le hb.le hc.le
    have e : ((8+((a/b)+(b/c)+(c/a)))*((a/b)*(b/c)+(b/c)*(c/a)+(c/a)*(a/b)))-(11*((a/b)+(b/c)+(c/a))) = (a^4*b*c + a^3*b^3 + 8*a^3*b^2*c - 11*a^3*b*c^2 + a^3*c^3 - 11*a^2*b^3*c + 3*a^2*b^2*c^2 + 8*a^2*b*c^3 + a*b^4*c + 8*a*b^3*c^2 - 11*a*b^2*c^3 + a*b*c^4 + b^3*c^3)/(a*b*c)^2 := by
      field_simp
      ring
    exact sub_nonneg.mp (e.symm ▸ (div_nonneg k (sq_nonneg (a*b*c))))
  have v := aux (a*b) b 1 (by positivity) hb (by norm_num)
  have j : 1/(a*b)=c := (div_eq_iff (by positivity : (a*b)≠0)).mpr (by linarith)
  rw [mul_div_cancel_right₀ _ hb.ne', div_one, j] at v
  exact v

end V2P

#print axioms V2P.q7
#print axioms V2P.q24
