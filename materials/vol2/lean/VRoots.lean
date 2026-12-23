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
namespace VRoots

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

private noncomputable def Gex136step (a b c : ℝ) := 2*a^3*(a + b)*(a + c)*(b + c) + 6*a*b*c*(a + b)*(a + c)*(b + c) - a*b*(a + c)*(b + c)*(2*a*(a + b) + 2*b*(a + b) + (a - b)^2) - a*c*(a + b)*(b + c)*(2*a*(a + c) + 2*c*(a + c) + (-a + c)^2) + 2*b^3*(a + b)*(a + c)*(b + c) - b*c*(a + b)*(a + c)*(2*b*(b + c) + 2*c*(b + c) + (b - c)^2) + 2*c^3*(a + b)*(a + c)*(b + c)
theorem ex136step (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    (a*b*(a+b+(a-b)^2/(2*(a+b))) + b*c*(b+c+(b-c)^2/(2*(b+c))) + c*a*(c+a+(c-a)^2/(2*(c+a)))) ≤ (a^3+b^3+c^3)+3*(a*b*c) := by
  obtain ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩ := paired a b c ha hb hc hab hbc hca
  obtain ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩ := paired b c a hb hc ha hbc hca hab
  obtain ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := paired c a b hc ha hb hca hab hbc
  have pair : (0<a ∧ 0<b) ∨ (0<b ∧ 0<c) ∨ (0<c ∧ 0<a) := by
    rcases ha.eq_or_lt with h|h
    · exact Or.inr (Or.inl ⟨by linarith,by linarith⟩)
    rcases hb.eq_or_lt with l|l
    · exact Or.inr (Or.inr ⟨by linarith,h⟩)
    exact Or.inl ⟨h,l⟩
  have hs : 0<a+b+c := by linarith
  have hx : 0<a^2*b+b^2*c+c^2*a := by rcases pair with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> positivity
  have hy : 0<a*b^2+b*c^2+c*a^2 := by rcases pair with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> positivity
  have hz : 0<a^2*b^2+b^2*c^2+c^2*a^2 := by rcases pair with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩ <;> positivity
  have g := cyclicGap Gex136step (by intros; unfold Gex136step; ring) (by intros; unfold Gex136step; ring_nf; positivity)
    (by intros; unfold Gex136step; ring_nf; positivity) a b c ha hb hc
  unfold Gex136step at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gex139step (a b c : ℝ) := 3*(a + b)*(a + c)*(b + c)*(a^2 + b^2 + c^2) - (a + b)*(a + c)*(b^2 + c^2)*(a + b + c) - (a + b)*(a^2 + c^2)*(b + c)*(a + b + c) - (a + c)*(a^2 + b^2)*(b + c)*(a + b + c)
theorem ex139step (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    ((a^2+b^2)/(a+b) + (b^2+c^2)/(b+c) + (c^2+a^2)/(c+a)) ≤ 3*(a^2+b^2+c^2)/(a+b+c) := by
  have g := cyclicGap Gex139step (by intros; unfold Gex139step; ring) (by intros; unfold Gex139step; ring_nf; positivity)
    (by intros; unfold Gex139step; ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gex139step at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private noncomputable def Gexq11step (a b c : ℝ) := -a^2*(b + c)*(a*b + c^2)*(a*c + b^2) + a*(a^2 + b*c)*(a*b + c^2)*(a*c + b^2) - b^2*(a + c)*(a^2 + b*c)*(a*b + c^2) + b*(a^2 + b*c)*(a*b + c^2)*(a*c + b^2) - c^2*(a + b)*(a^2 + b*c)*(a*c + b^2) + c*(a^2 + b*c)*(a*b + c^2)*(a*c + b^2)
theorem exq11step (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (a^2*(b+c)/(a^2+b*c) + b^2*(c+a)/(b^2+c*a) + c^2*(a+b)/(c^2+a*b)) ≤ (a+b+c) := by
  have g := cyclicGap Gexq11step (by intros; unfold Gexq11step; ring) (by intros; unfold Gexq11step; ring_nf; positivity)
    (by intros; unfold Gexq11step; ring_nf; positivity) a b c ha.le hb.le hc.le
  unfold Gexq11step at g
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  try rw [le_div_iff₀ (by positivity)]
  try rw [div_le_iff₀ (by positivity)]
  linarith only [g]

private theorem f136 (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    a*b*√(2*a^2+2*b^2) ≤ a*b*(a+b+(a-b)^2/(2*(a+b))) := by
  by_cases h : 0 < a+b
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have u := Real.sq_sqrt (show 0 ≤ 2*a^2+2*b^2 by positivity)
    rw [← sub_le_iff_le_add']
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (√(2*a^2+2*b^2)-(a+b))]
  have : a=0 := by linarith
  simp [this]
theorem ex136 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    a*b*√(2*a^2+2*b^2)+b*c*√(2*b^2+2*c^2)+c*a*√(2*c^2+2*a^2) ≤ a^3+b^3+c^3+3*(a*b*c) := by
  by_cases h : 0 < a+b ∧ 0 < b+c ∧ 0 < c+a
  · exact le_trans (add_le_add (add_le_add (f136 a b ha hb) (f136 b c hb hc)) (f136 c a hc ha))
      (ex136step a b c ha hb hc h.1 h.2.1 h.2.2)
  push_neg at h
  rcases ha.eq_or_lt with u|u
  · have l : b=0 ∨ c=0 := by
      by_cases hb' : b=0
      · exact Or.inl hb'
      have pb : 0<b := lt_of_le_of_ne hb (Ne.symm hb')
      exact Or.inr (by linarith [h (by linarith) (by linarith)])
    rcases l with e|e <;> simp [←u,e] <;> positivity
  have g : b+c≤0 := by
    by_contra! hh
    linarith [h (by linarith) hh]
  have j : b=0 := by linarith
  have i : c=0 := by linarith
  simp [j,i]; positivity
private theorem f139 (a b x : ℝ) (ha : 0<a) (hb : 0<b) (hx : x^3=(a^3+b^3)/2) :
    x ≤ (a^2+b^2)/(a+b) := by
  by_contra! h
  have g := pow_lt_pow_left₀ h (by positivity) (show (3:ℕ)≠0 by decide)
  rw [hx,div_pow] at g
  have e := (div_lt_iff₀ (by positivity)).mp g
  linarith only [e, mul_nonneg (show 0≤(a-b)^4 by positivity) (show 0≤a^2+a*b+b^2 by positivity)]
theorem ex139 (a b c x y z : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hx : x^3=(a^3+b^3)/2) (hy : y^3=(b^3+c^3)/2) (hz : z^3=(c^3+a^3)/2) :
    x+y+z ≤ 3*(a^2+b^2+c^2)/(a+b+c) :=
  le_trans (add_le_add (add_le_add (f139 a b x ha hb hx) (f139 b c y hb hc hy))
    (f139 c a z hc ha hz)) (ex139step a b c ha hb hc)
private theorem cs (a b c u v w : ℝ) :
    (a*u+b*v+c*w)^2 ≤ (a^2+b^2+c^2)*(u^2+v^2+w^2) := by
  linarith only [sq_nonneg (a*v-b*u),sq_nonneg (b*w-c*v),sq_nonneg (c*u-a*w)]
theorem q1_11 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a^2+b^2+c^2=3) :
    a^2*√(b+c)/√(a^2+b*c)+b^2*√(c+a)/√(b^2+c*a)+c^2*√(a+b)/√(c^2+a*b) ≤ 3 := by
  have e := cs a b c (a*√(b+c)/√(a^2+b*c)) (b*√(c+a)/√(b^2+c*a)) (c*√(a+b)/√(c^2+a*b))
  rw [h] at e
  simp only [div_pow,mul_pow,Real.sq_sqrt (show 0≤b+c by positivity),Real.sq_sqrt (show 0≤c+a by positivity),
    Real.sq_sqrt (show 0≤a+b by positivity),Real.sq_sqrt (show 0≤a^2+b*c by positivity),
    Real.sq_sqrt (show 0≤b^2+c*a by positivity),Real.sq_sqrt (show 0≤c^2+a*b by positivity)] at e
  have f : a+b+c≤3 := by nlinarith [sq_nonneg (a-1),sq_nonneg (b-1),sq_nonneg (c-1)]
  have g : (a*(a*√(b+c)/√(a^2+b*c))+b*(b*√(c+a)/√(b^2+c*a))+c*(c*√(a+b)/√(c^2+a*b)))^2 ≤ 9 := by
    linarith only [e, f, exq11step a b c ha hb hc]
  rw [show a^2*√(b+c)/√(a^2+b*c)+b^2*√(c+a)/√(b^2+c*a)+c^2*√(a+b)/√(c^2+a*b) =
    a*(a*√(b+c)/√(a^2+b*c))+b*(b*√(c+a)/√(b^2+c*a))+c*(c*√(a+b)/√(c^2+a*b)) by ring]
  nlinarith

end VRoots

#print axioms VRoots.ex136step
#print axioms VRoots.ex139step
#print axioms VRoots.exq11step
#print axioms VRoots.ex136
#print axioms VRoots.ex139
#print axioms VRoots.q1_11
