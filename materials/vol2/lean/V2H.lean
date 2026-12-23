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
namespace V2H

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

private noncomputable def Gexq23 (a b c : ℝ) := 27*a*b*c*(a + b + c)^2 - 270*a*b*c*(a^2 + b^2 + c^2) + 8*(a + b + c)^3*(a*b + a*c + b*c)
theorem exq23 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    270*(a^2+b^2+c^2)*(a*b*c) ≤ 8*(a*b+b*c+c*a)*(a+b+c)^3+27*(a*b*c)*(a+b+c)^2 := by
  have g := cyclicGap Gexq23 (by intros; unfold Gexq23; ring) (by
      intro x y z hx hy hz
      unfold Gexq23
      rcases le_total x y with s|s
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ y = x+k from ⟨y-x, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ x = y+k from ⟨x-y, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        rcases le_total d6 z with s|s
        · obtain ⟨d8, ed8⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ z = d6+k from ⟨z-d6, sub_nonneg.mpr s, by ring⟩)
          rw [ed8.2]
          have hd8 := ed8.1
          ring_nf; positivity
        · obtain ⟨d8, ed8⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d6 = z+k from ⟨d6-z, sub_nonneg.mpr s, by ring⟩)
          rw [ed8.2]
          have hd8 := ed8.1
          rcases le_total d8 z with s|s
          · obtain ⟨d10, ed10⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ z = d8+k from ⟨z-d8, sub_nonneg.mpr s, by ring⟩)
            rw [ed10.2]
            have hd10 := ed10.1
            ring_nf; positivity
          · obtain ⟨d10, ed10⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d8 = z+k from ⟨d8-z, sub_nonneg.mpr s, by ring⟩)
            rw [ed10.2]
            have hd10 := ed10.1
            rcases le_total z d10 with s|s
            · obtain ⟨d12, ed12⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d10 = z+k from ⟨d10-z, sub_nonneg.mpr s, by ring⟩)
              rw [ed12.2]
              have hd12 := ed12.1
              ring_nf; positivity
            · obtain ⟨d12, ed12⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ z = d10+k from ⟨z-d10, sub_nonneg.mpr s, by ring⟩)
              rw [ed12.2]
              have hd12 := ed12.1
              ring_nf; positivity)
    (by
      intro x y z hx hy hz
      unfold Gexq23
      rcases le_total x y with s|s
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ y = x+k from ⟨y-x, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        ring_nf; positivity
      · obtain ⟨d6, ed6⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ x = y+k from ⟨x-y, sub_nonneg.mpr s, by ring⟩)
        rw [ed6.2]
        have hd6 := ed6.1
        rcases le_total d6 z with s|s
        · obtain ⟨d8, ed8⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ z = d6+k from ⟨z-d6, sub_nonneg.mpr s, by ring⟩)
          rw [ed8.2]
          have hd8 := ed8.1
          ring_nf; positivity
        · obtain ⟨d8, ed8⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d6 = z+k from ⟨d6-z, sub_nonneg.mpr s, by ring⟩)
          rw [ed8.2]
          have hd8 := ed8.1
          rcases le_total d8 z with s|s
          · obtain ⟨d10, ed10⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ z = d8+k from ⟨z-d8, sub_nonneg.mpr s, by ring⟩)
            rw [ed10.2]
            have hd10 := ed10.1
            ring_nf; positivity
          · obtain ⟨d10, ed10⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d8 = z+k from ⟨d8-z, sub_nonneg.mpr s, by ring⟩)
            rw [ed10.2]
            have hd10 := ed10.1
            rcases le_total z d10 with s|s
            · obtain ⟨d12, ed12⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ d10 = z+k from ⟨d10-z, sub_nonneg.mpr s, by ring⟩)
              rw [ed12.2]
              have hd12 := ed12.1
              ring_nf; positivity
            · obtain ⟨d12, ed12⟩ := (show ∃ k : ℝ, 0 ≤ k ∧ z = d10+k from ⟨z-d10, sub_nonneg.mpr s, by ring⟩)
              rw [ed12.2]
              have hd12 := ed12.1
              ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gexq23 at g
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
theorem q6 (a b c : ℝ) :
    (4/7:ℝ)*(a+b+c)^4 ≤ (a+b)^4+(b+c)^4+(c+a)^4 := by
  have h : 4*(a+b+c)^2 ≤ 3*((a+b)^2+(b+c)^2+(c+a)^2) := by
    linarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  have t := pow_le_pow_left₀ (by positivity) h 2
  linarith only [t,sq_nonneg ((a+b)^2-(b+c)^2),sq_nonneg ((b+c)^2-(c+a)^2),
    sq_nonneg ((c+a)^2-(a+b)^2), sq_nonneg ((a+b+c)^2)]

theorem q9 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a*b*c=1) :
    (a+b+c-3)*(6-a*b-b*c-c*a) ≤ 4 := by
  let q := a*b+b*c+c*a
  have am (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hp : x*y*z=1) : 3≤x+y+z := by
    have v := ex211 x y z hx hy hz
    rw [hp] at v
    by_contra! h'
    have k := mul_pos (sub_pos.mpr h') (show 0<(x+y+z)^2+3*(x+y+z)+9 by positivity)
    linarith
  have h0 : (a*b)*(b*c)*(c*a)=1 := by
    calc
      _ = (a*b*c)^2 := by ring
      _ = 1 := by rw [h]; norm_num
  have k := am a b c ha.le hb.le hc.le h
  have hq : 3≤q := am (a*b) (b*c) (c*a) (by positivity) (by positivity) (by positivity) h0
  have t : 4*q*(a+b+c) ≤ q^3+9 := by
    have z := ex252 (a*b) (b*c) (c*a) (by positivity) (by positivity) (by positivity)
    have r : (a*b)*(b*c)+(b*c)*(c*a)+(c*a)*(a*b)=a+b+c := by
      linear_combination (a+b+c)*h
    unfold q
    linarith only [z,h0,congrArg (fun u : ℝ => (a*b+b*c+c*a)*u) r]
  rw [show 6-a*b-b*c-c*a = 6-q by unfold q; ring]
  rcases le_total 6 q with l|l
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr k) (sub_nonpos.mpr l)) (by norm_num)
  have g : 0 ≤ q^4-6*q^3-12*q^2+97*q-54 := by
    let y : ℝ := q-(9:ℝ)/2
    have j : 0 ≤ (y+(3:ℝ)/2)*(y+(21:ℝ)/2) := mul_nonneg (by dsimp [y,q] at *; linarith only [hq]) (by dsimp [y,q] at *; linarith only [hq])
    have m := mul_nonneg (sq_nonneg y) j
    have n := sq_nonneg (51*y-22)
    dsimp [y,q] at m n ⊢
    linarith only [m,n]
  apply le_of_mul_le_mul_left _ (show 0<4*q by linarith)
  linarith only [g,mul_le_mul_of_nonneg_right t (sub_nonneg.mpr l)]

theorem ex241 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hab : a≠b) (hbc : b≠c) (hca : c≠a) :
    4 ≤ (a*b+b*c+c*a)*(1/(a-b)^2+1/(b-c)^2+1/(c-a)^2) := by
  have aux (x y z : ℝ) (hz : 0≤z) (h : x≠y) (hx : z<x) (hy : z<y) :
      4 ≤ (x*y+y*z+z*x)*(1/(x-y)^2+1/(y-z)^2+1/(z-x)^2) := by
    have k := sub_ne_zero.mpr h
    have i := sub_pos.mpr hx
    have j := sub_pos.mpr hy
    rw [show (z-x)^2=(x-z)^2 by ring]
    have p : 4 ≤ ((x-z)*(y-z))*(1/(x-y)^2+1/(y-z)^2+1/(x-z)^2) := by
      have d : 0 < (x-y)^2 := sq_pos_of_ne_zero k
      field_simp
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_nonneg (mul_nonneg i.le j.le) (sq_nonneg ((x-y)^2-(x-z)*(y-z)))]
    apply p.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith only [mul_nonneg hz i.le,mul_nonneg hz j.le,sq_nonneg z]
  rcases lt_or_gt_of_ne hca with h|h
  · rcases lt_or_gt_of_ne hbc with u|u
    · linarith only [aux c a b hb hca u (u.trans h)]
    exact aux a b c hc hab h u
  rcases lt_or_gt_of_ne hab with v|v
  · linarith only [aux b c a ha hbc v h]
  linarith only [aux c a b hb hca (v.trans h) v]

end V2H

#print axioms V2H.exq23
#print axioms V2H.q6
#print axioms V2H.q9
#print axioms V2H.ex241
