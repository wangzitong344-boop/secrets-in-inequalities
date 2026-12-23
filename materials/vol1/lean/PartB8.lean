import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 10000000
namespace PartB8
private theorem sort4 (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (sw1 : ∀ a b c d, F a b c d = F b a c d)
    (sw2 : ∀ a b c d, F a b c d = F a c b d)
    (sw3 : ∀ a b c d, F a b c d = F a b d c)
    (ok : ∀ x y z w : ℝ, 0≤x → 0≤y → 0≤z → 0≤w →
      0 ≤ F (x+y+z+w) (y+z+w) (z+w) w)
    (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    0 ≤ F a b c d := by
  have h0 (p q r s : ℝ) (e : q≤p) (f : r≤q) (g : s≤r) (h : 0≤s) : 0≤F p q r s := by
    convert ok (p-q) (q-r) (r-s) s (sub_nonneg.mpr e) (sub_nonneg.mpr f)
      (sub_nonneg.mpr g) h using 2
    all_goals ring
  have h1 (p q r s : ℝ) (e : r≤p) (f : r≤q) (g : s≤r) (h : 0≤s) : 0≤F p q r s := by
    rcases le_total p q with l|l
    · rw [sw1]; exact h0 _ _ _ _ l e g h
    exact h0 _ _ _ _ l f g h
  have h2 (p q r s : ℝ) (e : q≤p) (f : s≤p) (g : s≤q) (i : s≤r) (h : 0≤s) : 0≤F p q r s := by
    rcases le_total q r with l|l
    · rw [sw2]; exact h1 _ _ _ _ e l g h
    exact h1 _ _ _ _ (l.trans e) l i h
  have h3 (p q r s : ℝ) (f : s≤p) (g : s≤q) (i : s≤r) (h : 0≤s) : 0≤F p q r s := by
    rcases le_total p q with l|l
    · rw [sw1]; exact h2 _ _ _ _ l g f i h
    exact h2 _ _ _ _ l f g i h
  have h4 (p q r s : ℝ) (f : r≤p) (g : r≤q) (i : 0≤r) (h : 0≤s) : 0≤F p q r s := by
    rcases le_total r s with l|l
    · rw [sw3]; exact h3 _ _ _ _ f g l i
    exact h3 _ _ _ _ (l.trans f) (l.trans g) l h
  have h5 (p q r s : ℝ) (f : q≤p) (g : 0≤q) (i : 0≤r) (h : 0≤s) : 0≤F p q r s := by
    rcases le_total q r with l|l
    · rw [sw2]; exact h4 _ _ _ _ f l g h
    exact h4 _ _ _ _ (l.trans f) l i h
  rcases le_total a b with l|l
  · rw [sw1]; exact h5 _ _ _ _ l ha hc hd
  exact h5 _ _ _ _ l hb hc hd

private theorem sort3 (F : ℝ → ℝ → ℝ → ℝ)
    (sw1 : ∀ a b c, F a b c = F b a c)
    (sw2 : ∀ a b c, F a b c = F a c b)
    (ok : ∀ x y z : ℝ, 0≤x → 0≤y → 0≤z → 0 ≤ F (x+y+z) (y+z) z)
    (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ F a b c := by
  have h0 (p q r : ℝ) (e : q≤p) (f : r≤q) (g : 0≤r) : 0≤F p q r := by
    convert ok (p-q) (q-r) r (sub_nonneg.mpr e) (sub_nonneg.mpr f) g using 2
    all_goals ring
  have h1 (p q r : ℝ) (e : r≤p) (f : r≤q) (g : 0≤r) : 0≤F p q r := by
    rcases le_total p q with l|l
    · rw [sw1]; exact h0 _ _ _ l e g
    exact h0 _ _ _ l f g
  have h2 (p q r : ℝ) (e : q≤p) (f : 0≤q) (g : 0≤r) : 0≤F p q r := by
    rcases le_total q r with l|l
    · rw [sw2]; exact h1 _ _ _ e l f
    exact h1 _ _ _ (l.trans e) l g
  rcases le_total a b with l|l
  · rw [sw1]; exact h2 _ _ _ l ha hc
  exact h2 _ _ _ l hb hc

theorem ex721 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    a*b*(a+b)+b*c*(b+c)+c*a*(c+a) ≤ a^3+b^3+c^3+3*a*b*c := by
  apply sub_nonneg.mp
  exact sort3 (fun a b c => a^3+b^3+c^3+3*a*b*c-(a*b*(a+b)+b*c*(b+c)+c*a*(c+a)))
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc

private theorem p811 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ 2*(a^4 + b^4 + c^4)+a*b*c*(a+b+c)-(a+b+c)*(a^3 + b^3 + c^3) := by
  exact sort3 (fun a b c => 2*(a^4 + b^4 + c^4)+a*b*c*(a+b+c)-(a+b+c)*(a^3 + b^3 + c^3))
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc

private theorem p812 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ 4*(a^2 + b^2 + c^2)^3-9*(a^2*(b+c)*(b^3+c^3) + b^2*(c+a)*(c^3+a^3) + c^2*(a+b)*(a^3+b^3)) := by
  exact sort3 (fun a b c => 4*(a^2 + b^2 + c^2)^3-9*(a^2*(b+c)*(b^3+c^3) + b^2*(c+a)*(c^3+a^3) + c^2*(a+b)*(a^3+b^3)))
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc

private theorem p821 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ (a+b+c)^4-16*(a^2*b^2 + b^2*c^2 + c^2*a^2)-8*a*b*c*(a+b+c) := by
  exact sort3 (fun a b c => (a+b+c)^4-16*(a^2*b^2 + b^2*c^2 + c^2*a^2)-8*a*b*c*(a+b+c))
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc

private theorem p827 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ (a*b + b*c + c*a)*(a+b+c)^5-8*(a^2*b^2 + b^2*c^2 + c^2*a^2)*((a^2 + b^2 + c^2)*(a+b+c)+16*a*b*c) := by
  exact sort3 (fun a b c => (a*b + b*c + c*a)*(a+b+c)^5-8*(a^2*b^2 + b^2*c^2 + c^2*a^2)*((a^2 + b^2 + c^2)*(a+b+c)+16*a*b*c))
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc

private theorem p828 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ (a^2 + b^2 + c^2)*(a+b+c)^4-32*((a^3*b^3 + b^3*c^3 + c^3*a^3)+4*a^2*b^2*c^2) := by
  exact sort3 (fun a b c => (a^2 + b^2 + c^2)*(a+b+c)^4-32*((a^3*b^3 + b^3*c^3 + c^3*a^3)+4*a^2*b^2*c^2))
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc

theorem ex811 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a+b+c=2) : (a^3 + b^3 + c^3) ≤ (a^4 + b^4 + c^4)+a*b*c := by
  have g := p811 a b c ha hb hc
  rw [h] at g
  linarith

theorem ex821 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a+b+c=2) : (a^2*b^2 + b^2*c^2 + c^2*a^2)+a*b*c ≤ 1 := by
  have g := p821 a b c ha hb hc
  rw [h] at g
  linarith

theorem ex827 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a+b+c=1) : 8*(a^2*b^2 + b^2*c^2 + c^2*a^2) ≤ (a*b + b*c + c*a)/((a^2 + b^2 + c^2)+16*a*b*c) := by
  have g := p827 a b c ha hb hc
  rw [h] at g
  have p : 0 < (a^2 + b^2 + c^2)+16*a*b*c := by
    linarith only [congrArg (fun x : ℝ => x^2) h,sq_nonneg (a-b),sq_nonneg (b-c),
      sq_nonneg (c-a),show 0≤a*b*c by positivity]
  rw [le_div_iff₀ p]
  linarith

theorem ex828 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a+b+c=2) :
    2*((a^3*b^3 + b^3*c^3 + c^3*a^3)+4*a^2*b^2*c^2) ≤ (a^2 + b^2 + c^2) := by
  have g := p828 a b c ha hb hc
  rw [h] at g
  linarith

theorem ex832 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : ((a*b + b*c + c*a)/3)^3 ≤ (((a+b) * (b+c) * (c+a))/8)^2 := by
  apply sub_nonneg.mp
  exact sort3 (fun a b c => (((a+b) * (b+c) * (c+a))/8)^2-((a*b + b*c + c*a)/3)^3)
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc

private theorem denPos (b c : ℝ) (h : 0 < b+c) : 0 < b^2-b*c+c^2 ∧ 0<2*b^2-b*c+2*c^2 := by
  constructor <;> linarith only [sq_pos_of_pos h,sq_nonneg (b-c)]
private theorem p813 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ 1*((a^2)*(2*c^2-c*a+2*a^2)*(2*a^2-a*b+2*b^2) + (b^2)*(2*a^2-a*b+2*b^2)*(2*b^2-b*c+2*c^2) + (c^2)*(2*b^2-b*c+2*c^2)*(2*c^2-c*a+2*a^2))-(1)*((2*b^2-b*c+2*c^2) * (2*c^2-c*a+2*a^2) * (2*a^2-a*b+2*b^2)) := by
  exact sort3 (fun a b c => 1*((a^2)*(2*c^2-c*a+2*a^2)*(2*a^2-a*b+2*b^2) + (b^2)*(2*a^2-a*b+2*b^2)*(2*b^2-b*c+2*c^2) + (c^2)*(2*b^2-b*c+2*c^2)*(2*c^2-c*a+2*a^2))-(1)*((2*b^2-b*c+2*c^2) * (2*c^2-c*a+2*a^2) * (2*a^2-a*b+2*b^2)))
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc

theorem ex813 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) : 1 ≤ (a^2/(2*b^2-b*c+2*c^2) + b^2/(2*c^2-c*a+2*a^2) + c^2/(2*a^2-a*b+2*b^2)) := by
  have g := p813 a b c ha hb hc
  have p0 := (denPos b c hbc).2
  have p1 := (denPos c a hca).2
  have p2 := (denPos a b hab).2
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [g]
private theorem p814 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ 1*((a^3)*(c^2-c*a+a^2)*(a^2-a*b+b^2) + (b^3)*(a^2-a*b+b^2)*(b^2-b*c+c^2) + (c^3)*(b^2-b*c+c^2)*(c^2-c*a+a^2))-((a+b+c))*((b^2-b*c+c^2) * (c^2-c*a+a^2) * (a^2-a*b+b^2)) := by
  exact sort3 (fun a b c => 1*((a^3)*(c^2-c*a+a^2)*(a^2-a*b+b^2) + (b^3)*(a^2-a*b+b^2)*(b^2-b*c+c^2) + (c^3)*(b^2-b*c+c^2)*(c^2-c*a+a^2))-((a+b+c))*((b^2-b*c+c^2) * (c^2-c*a+a^2) * (a^2-a*b+b^2)))
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc

theorem ex814 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) : (a+b+c) ≤ (a^3/(b^2-b*c+c^2) + b^3/(c^2-c*a+a^2) + c^3/(a^2-a*b+b^2)) := by
  have g := p814 a b c ha hb hc
  have p0 := (denPos b c hbc).1
  have p1 := (denPos c a hca).1
  have p2 := (denPos a b hab).1
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [g]
private theorem p824 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ 6*(a^3 + b^3 + c^3)*((a)*(c+a)*(a+b) + (b)*(a+b)*(b+c) + (c)*(b+c)*(c+a))-(10*(a^3 + b^3 + c^3)-3*a*b*c)*((b+c) * (c+a) * (a+b)) := by
  exact sort3 (fun a b c => 6*(a^3 + b^3 + c^3)*((a)*(c+a)*(a+b) + (b)*(a+b)*(b+c) + (c)*(b+c)*(c+a))-(10*(a^3 + b^3 + c^3)-3*a*b*c)*((b+c) * (c+a) * (a+b)))
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc

theorem ex824 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) : 5/3 ≤ (a/(b+c) + b/(c+a) + c/(a+b))+a*b*c/(2*(a^3 + b^3 + c^3)) := by
  have g := p824 a b c ha.le hb.le hc.le
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]
private theorem p833 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ -(1*(((2*a+b+c)^2)*(2*b^2+(c+a)^2)*(2*c^2+(a+b)^2) + ((2*b+c+a)^2)*(2*c^2+(a+b)^2)*(2*a^2+(b+c)^2) + ((2*c+a+b)^2)*(2*a^2+(b+c)^2)*(2*b^2+(c+a)^2))-(8)*((2*a^2+(b+c)^2) * (2*b^2+(c+a)^2) * (2*c^2+(a+b)^2))) := by
  exact sort3 (fun a b c => -(1*(((2*a+b+c)^2)*(2*b^2+(c+a)^2)*(2*c^2+(a+b)^2) + ((2*b+c+a)^2)*(2*c^2+(a+b)^2)*(2*a^2+(b+c)^2) + ((2*c+a+b)^2)*(2*a^2+(b+c)^2)*(2*b^2+(c+a)^2))-(8)*((2*a^2+(b+c)^2) * (2*b^2+(c+a)^2) * (2*c^2+(a+b)^2))))
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc

theorem ex833 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : 0<a+b+c) : ((2*a+b+c)^2/(2*a^2+(b+c)^2) + (2*b+c+a)^2/(2*b^2+(c+a)^2) + (2*c+a+b)^2/(2*c^2+(a+b)^2)) ≤ 8 := by
  have g := p833 a b c ha hb hc
  have p0 : 0<2*a^2+(b+c)^2 := by nlinarith only [sq_pos_of_pos h,sq_nonneg (a-(b+c)),sq_nonneg a]
  have p1 : 0<2*b^2+(c+a)^2 := by nlinarith only [sq_pos_of_pos h,sq_nonneg (b-(c+a)),sq_nonneg b]
  have p2 : 0<2*c^2+(a+b)^2 := by nlinarith only [sq_pos_of_pos h,sq_nonneg (c-(a+b)),sq_nonneg c]
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith only [g]
private theorem p834 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ 5*(((b+c-a)^2)*((c+a)^2+b^2)*((a+b)^2+c^2) + ((c+a-b)^2)*((a+b)^2+c^2)*((b+c)^2+a^2) + ((a+b-c)^2)*((b+c)^2+a^2)*((c+a)^2+b^2))-(3)*(((b+c)^2+a^2) * ((c+a)^2+b^2) * ((a+b)^2+c^2)) := by
  exact sort3 (fun a b c => 5*(((b+c-a)^2)*((c+a)^2+b^2)*((a+b)^2+c^2) + ((c+a-b)^2)*((a+b)^2+c^2)*((b+c)^2+a^2) + ((a+b-c)^2)*((b+c)^2+a^2)*((c+a)^2+b^2))-(3)*(((b+c)^2+a^2) * ((c+a)^2+b^2) * ((a+b)^2+c^2)))
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc

theorem ex834 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : 0<a+b+c) : 3/5 ≤ ((b+c-a)^2/((b+c)^2+a^2) + (c+a-b)^2/((c+a)^2+b^2) + (a+b-c)^2/((a+b)^2+c^2)) := by
  have g := p834 a b c ha hb hc
  have p0 : 0<(b+c)^2+a^2 := by nlinarith only [sq_pos_of_pos h,sq_nonneg (a-(b+c)),sq_nonneg a]
  have p1 : 0<(c+a)^2+b^2 := by nlinarith only [sq_pos_of_pos h,sq_nonneg (b-(c+a)),sq_nonneg b]
  have p2 : 0<(a+b)^2+c^2 := by nlinarith only [sq_pos_of_pos h,sq_nonneg (c-(a+b)),sq_nonneg c]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]
private theorem p835 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ -((a+b+c)*(((2*a+b+c)^2)*(4*b^3+(c+a)^3)*(4*c^3+(a+b)^3) + ((2*b+c+a)^2)*(4*c^3+(a+b)^3)*(4*a^3+(b+c)^3) + ((2*c+a+b)^2)*(4*a^3+(b+c)^3)*(4*b^3+(c+a)^3))-(12)*((4*a^3+(b+c)^3) * (4*b^3+(c+a)^3) * (4*c^3+(a+b)^3))) := by
  exact sort3 (fun a b c => -((a+b+c)*(((2*a+b+c)^2)*(4*b^3+(c+a)^3)*(4*c^3+(a+b)^3) + ((2*b+c+a)^2)*(4*c^3+(a+b)^3)*(4*a^3+(b+c)^3) + ((2*c+a+b)^2)*(4*a^3+(b+c)^3)*(4*b^3+(c+a)^3))-(12)*((4*a^3+(b+c)^3) * (4*b^3+(c+a)^3) * (4*c^3+(a+b)^3))))
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc

theorem ex835 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) : ((2*a+b+c)^2/(4*a^3+(b+c)^3) + (2*b+c+a)^2/(4*b^3+(c+a)^3) + (2*c+a+b)^2/(4*c^3+(a+b)^3)) ≤ 12/(a+b+c) := by
  have g := p835 a b c ha.le hb.le hc.le
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]
private theorem p838 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ 4*(a*b + b*c + c*a)*((1)*((b+c)^2)*((c+a)^2) + (1)*((c+a)^2)*((a+b)^2) + (1)*((a+b)^2)*((b+c)^2))-(9)*(((a+b)^2) * ((b+c)^2) * ((c+a)^2)) := by
  exact sort3 (fun a b c => 4*(a*b + b*c + c*a)*((1)*((b+c)^2)*((c+a)^2) + (1)*((c+a)^2)*((a+b)^2) + (1)*((a+b)^2)*((b+c)^2))-(9)*(((a+b)^2) * ((b+c)^2) * ((c+a)^2)))
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc

theorem ex838 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) : 9/(4*(a*b + b*c + c*a)) ≤ (1/((a+b)^2) + 1/((b+c)^2) + 1/((c+a)^2)) := by
  have g := p838 a b c ha hb hc
  have p : 0<(a*b + b*c + c*a) := by
    rcases ha.eq_or_lt with e|e
    · have b0 : 0<b := by linarith
      have c0 : 0<c := by linarith
      positivity
    linarith only [mul_pos e hbc,mul_nonneg hb hc]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]

private theorem cross1 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    1/(1+a/b+b/c)=b*c/(b*c+a*c+b^2) := by field_simp; ring
private theorem cross2 (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    1/(2+a/b)=b/(2*b+a) := by field_simp
private theorem cross3 (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    1/(1+3*(a/b))=b/(b+3*a) := by field_simp
private theorem cross4 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    1/(1+a/b+b/c+c/a)=a*b*c/(a*b*c+a^2*c+b^2*a+c^2*b) := by field_simp; ring
private theorem cross5 (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    1/(3*(a/b)^2+(a/b-1)^2)=b^2/(3*a^2+(a-b)^2) := by field_simp
private theorem cross6 (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    1/((a/b)^2-a/b+1)=b^2/(a^2-a*b+b^2) := by
  have h : 0 < a^2-a*b+b^2 := by nlinarith [sq_nonneg (a-b)]
  have g : 0 < (a/b)^2-a/b+1 := by nlinarith [sq_nonneg (a/b-1)]
  rw [div_eq_div_iff g.ne' h.ne']
  field_simp
  ring
noncomputable def gap823 (a b c : ℝ) := ((b)*(2*c+b)*(2*a+c) + (c)*(2*a+c)*(2*b+a) + (a)*(2*b+a)*(2*c+b))*((b*c+a*c+b^2) * (c*a+b*a+c^2) * (a*b+c*b+a^2))-((b*c)*(c*a+b*a+c^2)*(a*b+c*b+a^2) + (c*a)*(a*b+c*b+a^2)*(b*c+a*c+b^2) + (a*b)*(b*c+a*c+b^2)*(c*a+b*a+c^2))*((2*b+a) * (2*c+b) * (2*a+c))
private theorem case823_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap823 (x+y+z) (y+z) z := by
  unfold gap823
  ring_nf
  positivity
private theorem case823_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap823 (y+z) (x+y+z) z := by
  unfold gap823
  ring_nf
  positivity
theorem nonneg823 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap823 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap823 u v w := by
    rcases le_total v u with h | h
    · convert case823_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case823_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap823
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap823
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap823
      ring
private theorem mid823 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) : (1/(1+(a/b)+(b/c)) + 1/(1+(b/c)+(c/a)) + 1/(1+(c/a)+(a/b))) ≤ (1/(2+(a/b)) + 1/(2+(b/c)) + 1/(2+(c/a))) := by
  have g := nonneg823 a b c ha.le hb.le hc.le
  unfold gap823 at g
  rw [cross1 a b c ha hb hc]
  rw [cross1 b c a hb hc ha]
  rw [cross1 c a b hc ha hb]
  rw [cross2 a b ha hb]
  rw [cross2 b c hb hc]
  rw [cross2 c a hc ha]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]
theorem ex823 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (_hc : 0<c) (h : a*b*c=1) : (1/(1+a+b) + 1/(1+b+c) + 1/(1+c+a)) ≤ (1/(2+a) + 1/(2+b) + 1/(2+c)) := by
  have u := mid823 (a*b) b 1 (by positivity) hb one_pos
  rw [mul_div_cancel_right₀ _ hb.ne',div_one,show 1/(a*b)=c by field_simp; linarith] at u
  exact u
noncomputable def gap826 (a b c : ℝ) := ((b)*(c+3*b)*(a+3*c) + (c)*(a+3*c)*(b+3*a) + (a)*(b+3*a)*(c+3*b))*(a*b*c+a^2*c+b^2*a+c^2*b)+a*b*c*((b+3*a) * (c+3*b) * (a+3*c))-((b+3*a) * (c+3*b) * (a+3*c))*(a*b*c+a^2*c+b^2*a+c^2*b)
private theorem case826_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap826 (x+y+z) (y+z) z := by
  unfold gap826
  ring_nf
  positivity
private theorem case826_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap826 (y+z) (x+y+z) z := by
  unfold gap826
  ring_nf
  positivity
theorem nonneg826 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap826 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap826 u v w := by
    rcases le_total v u with h | h
    · convert case826_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case826_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap826
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap826
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap826
      ring
private theorem mid826 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) : 1 ≤ (1/(1+3*(a/b)) + 1/(1+3*(b/c)) + 1/(1+3*(c/a)))+1/(1+(a/b)+(b/c)+(c/a)) := by
  have g := nonneg826 a b c ha.le hb.le hc.le
  unfold gap826 at g
  rw [cross3 a b ha hb]
  rw [cross3 b c hb hc]
  rw [cross3 c a hc ha]
  rw [cross4 a b c ha hb hc]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [g]
theorem ex826 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (_hc : 0<c) (h : a*b*c=1) : 1 ≤ (1/(1+3*a) + 1/(1+3*b) + 1/(1+3*c))+1/(1+a+b+c) := by
  have u := mid826 (a*b) b 1 (by positivity) hb one_pos
  rw [mul_div_cancel_right₀ _ hb.ne',div_one,show 1/(a*b)=c by field_simp; linarith] at u
  exact u
noncomputable def gap841 (a b c : ℝ) := 1*((b^2)*(3*b^2+(b-c)^2)*(3*c^2+(c-a)^2) + (c^2)*(3*c^2+(c-a)^2)*(3*a^2+(a-b)^2) + (a^2)*(3*a^2+(a-b)^2)*(3*b^2+(b-c)^2))-(1)*((3*a^2+(a-b)^2) * (3*b^2+(b-c)^2) * (3*c^2+(c-a)^2))
private theorem case841_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap841 (x+y+z) (y+z) z := by
  unfold gap841
  ring_nf
  positivity
private theorem case841_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap841 (y+z) (x+y+z) z := by
  unfold gap841
  ring_nf
  positivity
theorem nonneg841 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap841 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap841 u v w := by
    rcases le_total v u with h | h
    · convert case841_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case841_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap841
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap841
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap841
      ring
private theorem mid841 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) : 1 ≤ (1/(3*(a/b)^2+((a/b)-1)^2) + 1/(3*(b/c)^2+((b/c)-1)^2) + 1/(3*(c/a)^2+((c/a)-1)^2)) := by
  have g := nonneg841 a b c ha.le hb.le hc.le
  unfold gap841 at g
  rw [cross5 a b ha hb]
  rw [cross5 b c hb hc]
  rw [cross5 c a hc ha]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [g]
theorem ex841 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (_hc : 0<c) (h : a*b*c=1) : 1 ≤ (1/(3*a^2+(a-1)^2) + 1/(3*b^2+(b-1)^2) + 1/(3*c^2+(c-1)^2)) := by
  have u := mid841 (a*b) b 1 (by positivity) hb one_pos
  rw [mul_div_cancel_right₀ _ hb.ne',div_one,show 1/(a*b)=c by field_simp; linarith] at u
  exact u
noncomputable def gap842 (a b c : ℝ) := -(1*((b^2)*(b^2-b*c+c^2)*(c^2-c*a+a^2) + (c^2)*(c^2-c*a+a^2)*(a^2-a*b+b^2) + (a^2)*(a^2-a*b+b^2)*(b^2-b*c+c^2))-(3)*((a^2-a*b+b^2) * (b^2-b*c+c^2) * (c^2-c*a+a^2)))
private theorem case842_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap842 (x+y+z) (y+z) z := by
  unfold gap842
  ring_nf
  positivity
private theorem case842_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap842 (y+z) (x+y+z) z := by
  unfold gap842
  ring_nf
  positivity
theorem nonneg842 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap842 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap842 u v w := by
    rcases le_total v u with h | h
    · convert case842_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case842_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap842
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap842
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap842
      ring
private theorem mid842 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) : (1/((a/b)^2-(a/b)+1) + 1/((b/c)^2-(b/c)+1) + 1/((c/a)^2-(c/a)+1)) ≤ 3 := by
  have g := nonneg842 a b c ha.le hb.le hc.le
  unfold gap842 at g
  rw [cross6 a b ha hb]
  rw [cross6 b c hb hc]
  rw [cross6 c a hc ha]
  have z0 : 0 < a^2-a*b+b^2 := by nlinarith [sq_nonneg (a-b)]
  have z1 : 0 < b^2-b*c+c^2 := by nlinarith [sq_nonneg (b-c)]
  have z2 : 0 < c^2-c*a+a^2 := by nlinarith [sq_nonneg (c-a)]
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith only [g]
theorem ex842 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (_hc : 0<c) (h : a*b*c=1) : (1/(a^2-a+1) + 1/(b^2-b+1) + 1/(c^2-c+1)) ≤ 3 := by
  have u := mid842 (a*b) b 1 (by positivity) hb one_pos
  rw [mul_div_cancel_right₀ _ hb.ne',div_one,show 1/(a*b)=c by field_simp; linarith] at u
  exact u
private theorem recTerm (a t u : ℝ) (_ha : 0≤a) (ht : 0<t) (hu : 0<u) :
    a^2*(3*u^2-t) ≤ 2*u^3*(a^2/√t) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [show 0 ≤ a^2*(√t-u)^2*(√t+2*u) by positivity,
    congrArg (fun w : ℝ => a^2*√t*w) (sq_sqrt ht.le)]
theorem ex812 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) : 3/2 ≤ (a^2/√((b+c)*(b^3+c^3)) + b^2/√((c+a)*(c^3+a^3)) + c^2/√((a+b)*(a^3+b^3))) := by
  let u := 2*(a^2+b^2+c^2)/3
  have hu : 0<u := by unfold u; positivity
  have h := p812 a b c ha.le hb.le hc.le
  have p := recTerm a ((b+c)*(b^3+c^3)) u ha.le (by positivity) hu
  have q := recTerm b ((c+a)*(c^3+a^3)) u hb.le (by positivity) hu
  have r := recTerm c ((a+b)*(a^3+b^3)) u hc.le (by positivity) hu
  apply le_of_mul_le_mul_left _ (show 0<2*u^3 by positivity)
  have e : 3*u^2*(a^2+b^2+c^2)-3*u^3=4/9*(a^2+b^2+c^2)^3 := by unfold u; ring
  linarith only [p,q,r,e,h]
private theorem radTerm (a b c : ℝ) (ha : 0≤a) :
    2*a^2*√(b^2-b*c+c^2) ≤ a*(a^2+b^2-b*c+c^2) := by
  have p : 0≤b^2-b*c+c^2 := by nlinarith [sq_nonneg (b-c)]
  linarith only [mul_nonneg ha (sq_nonneg (a-√(b^2-b*c+c^2))),
    congrArg (fun w : ℝ => a*w) (sq_sqrt p)]
theorem ex815 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : (a^2*√(b^2-b*c+c^2) + b^2*√(c^2-c*a+a^2) + c^2*√(a^2-a*b+b^2)) ≤ a^3+b^3+c^3 := by
  linarith only [ex721 a b c ha hb hc,radTerm a b c ha,radTerm b c a hb,radTerm c a b hc]
private theorem radInv (a t u : ℝ) (ha : 0≤a) (ht : 0<t) (_hu : 0<u) :
    2*a^2 ≤ a^3/√t + a*√t ∧ 2*u*a*√t ≤ a*(u^2+t) := by
  constructor
  · rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg ha (sq_nonneg (a-√t))]
  · linarith only [mul_nonneg ha (sq_nonneg (u-√t)),congrArg (fun w : ℝ => a*w) (sq_sqrt ht.le)]
theorem ex816 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) : (a^2 + b^2 + c^2) ≤ (a^3/√(b^2-b*c+c^2) + b^3/√(c^2-c*a+a^2) + c^3/√(a^2-a*b+b^2)) := by
  have s : 0 < a+b+c := by linarith
  have d : 0 < a^2+b^2+c^2 := by nlinarith [sq_pos_of_pos hab,sq_nonneg (a-b)]
  let u := (a^2+b^2+c^2)/(a+b+c)
  have hu : 0<u := div_pos d s
  have e : u*(a+b+c)=a^2+b^2+c^2 := div_mul_cancel₀ _ s.ne'
  obtain ⟨p,q⟩ := radInv a _ u ha (denPos b c hbc).1 hu
  obtain ⟨r,t⟩ := radInv b _ u hb (denPos c a hca).1 hu
  obtain ⟨v,w⟩ := radInv c _ u hc (denPos a b hab).1 hu
  have l : a*√(b^2-b*c+c^2)+b*√(c^2-c*a+a^2)+c*√(a^2-a*b+b^2) ≤ a^2+b^2+c^2 := by
    apply le_of_mul_le_mul_left _ hu
    apply le_of_mul_le_mul_left _ s
    linarith only [p811 a b c ha hb hc,mul_le_mul_of_nonneg_left q s.le,
      mul_le_mul_of_nonneg_left t s.le,mul_le_mul_of_nonneg_left w s.le,
      congrArg (fun x : ℝ => x^2) e,congrArg (fun x : ℝ => x*(a^2+b^2+c^2)) e]
  linarith only [p,r,v,l]

theorem ex822 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (h : a^2+b^2+c^2=1) : a+b+c ≤ √2+9*a*b*c/4 := by
  let u := a+b+c
  have e : u^2 ≤ 3 := by unfold u; linarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  have f : (u^2-2)*(u^2+1) ≤ 12*u*(a*b*c) := by
    unfold u
    linarith only [p811 a b c ha hb hc,congrArg (fun x : ℝ => x^2) h,
      congrArg (fun x : ℝ => x*(a+b+c)^2) h]
  have t := sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have r := sqrt_nonneg 2
  rcases le_total u (√2) with i|i
  · exact i.trans (le_add_of_nonneg_right (by positivity))
  have g : 7*u ≤ 9*√2 := by
    apply le_of_not_gt
    intro j
    linarith only [e,t,mul_pos (sub_pos.mpr j) (show 0<7*u+9*√2 by linarith)]
  have m : 0<u := by linarith [show 0<√2 by positivity]
  apply le_of_mul_le_mul_left _ m
  change u*u ≤ u*_
  have l : 0 ≤ (u-√2)*(u+√2)*(u^2-2) := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr i) (by positivity)) (by nlinarith)
  have r1 : 16*u*(u-√2) ≤ 3*(u^2-2)*(u^2+1) := by
    have r2 := mul_nonneg (sub_nonneg.mpr i) (sub_nonneg.mpr g)
    linear_combination 3*l+r2+(-3*u^2-3)*t
  linear_combination r1/16 + 3*f/16
theorem ex825 (a b c : ℝ) (h : a+b+c=3) :
    9*(a*b+b*c+c*a) ≤ (1+a+a^2)*(1+b+b^2)*(1+c+c^2) := by
  rw [show c=3-a-b by linarith]
  let z := a*b*(3-a-b)-1
  let y := 3-(a*b+b*(3-a-b)+(3-a-b)*a)
  have f := sq_nonneg (z-y)
  have g := sq_nonneg z
  have j := sq_nonneg y
  unfold z y at f
  unfold z at g
  unfold y at j
  linarith only [f,g,j]

private theorem log3 (u : ℝ) (hu : 0≤u) (h : u≤11) :
    log (1+u) ≤ 3*u*(1+u)/(u + (u + 1)^2 + 2) := by
  have hcert : 0 ≤ (2938779969217488)*u^13*(11-u)^0+(72436461069970800)*u^12*(11-u)^1+(68435585420039640)*u^11*(11-u)^2+(31112045799281568)*u^10*(11-u)^3+(8813821197856950)*u^9*(11-u)^4+(1710676249105824)*u^8*(11-u)^5+(236605061409255)*u^7*(11-u)^6+(23545610287155)*u^6*(11-u)^7+(1661536126404)*u^5*(11-u)^8+(79496597070)*u^4*(11-u)^9+(2328717600)*u^3*(11-u)^10+(31755240)*u^2*(11-u)^11 := by
    have hb : 0 ≤ 11-u := by linarith
    positivity
  have cert : 0 ≤ -720*u^13 + 297*u^12 + 48978*u^11 + 345789*u^10 + 1311390*u^9 + 3274425*u^8 + 5752782*u^7 + 7251363*u^6 + 6492474*u^5 + 3958470*u^4 + 1487160*u^3 + 262440*u^2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<(11:ℝ)^13 by norm_num)
    linarith only [hcert]
  let d := (u + (u + 1)^2 + 2)
  let r := 3*u*(1+u)
  have hd : 0<d := by unfold d; positivity
  have hr : 0≤r := by unfold r; positivity
  apply (log_le_iff_le_exp (by positivity)).mpr
  change 1+u ≤ exp (r/d)
  refine le_trans ?_ (sum_le_exp_of_nonneg (div_nonneg hr hd.le) 7)
  norm_num [sum_range_succ,Nat.factorial]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  have w := mul_nonneg cert (show 0≤d^15 by positivity)
  unfold r d
  unfold d at w
  linarith only [w]
private theorem log2 (u : ℝ) (hu : 0≤u) (h : u≤3) :
    log (1+u) ≤ 2*u*(1+u)/((u + 1)^2 + 1) := by
  have hcert : 0 ≤ (85752)*u^9*(3-u)^0+(2589840)*u^8*(3-u)^1+(3797280)*u^7*(3-u)^2+(2543184)*u^6*(3-u)^3+(974160)*u^5*(3-u)^4+(224208)*u^4*(3-u)^5+(29376)*u^3*(3-u)^6+(1728)*u^2*(3-u)^7 := by
    have hb : 0 ≤ 3-u := by linarith
    positivity
  have cert : 0 ≤ -24*u^9 - 48*u^8 + 80*u^7 + 496*u^6 + 960*u^5 + 1040*u^4 + 640*u^3 + 192*u^2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<(3:ℝ)^9 by norm_num)
    linarith only [hcert]
  let d := ((u + 1)^2 + 1)
  let r := 2*u*(1+u)
  have hd : 0<d := by unfold d; positivity
  have hr : 0≤r := by unfold r; positivity
  apply (log_le_iff_le_exp (by positivity)).mpr
  change 1+u ≤ exp (r/d)
  refine le_trans ?_ (sum_le_exp_of_nonneg (div_nonneg hr hd.le) 5)
  norm_num [sum_range_succ,Nat.factorial]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  have w := mul_nonneg cert (show 0≤d^6 by positivity)
  unfold r d
  unfold d at w
  linarith only [w]
private theorem log7 (u : ℝ) (hu : 0≤u) (h : u≤7/4) :
    u ≤ log (1+u+u^2) := by
  have hcert : 0 ≤ (9213603818265/4194304)*u^10*((7/4)-u)^0+(55723086533625/524288)*u^9*((7/4)-u)^1+(501296520998875/786432)*u^8*((7/4)-u)^2+(21288597740375/12288)*u^7*((7/4)-u)^3+(4089255303875/1536)*u^6*((7/4)-u)^4+(79268629125/32)*u^5*((7/4)-u)^5+(1391293750)*u^4*((7/4)-u)^6+(436100000)*u^3*((7/4)-u)^7+(58800000)*u^2*((7/4)-u)^8 := by
    have hb : 0 ≤ (7/4)-u := by linarith
    positivity
  have cert : 0 ≤ -15*u^10/4 - 125*u^9/2 - 9125*u^8/12 - 21500*u^7/3 - 161000*u^6/3 - 324000*u^5 - 1600000*u^4 - 6400000*u^3 + 19200000*u^2 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<((7/4):ℝ)^10 by norm_num)
    linarith only [hcert]
  apply (le_log_iff_exp_le (by positivity)).mpr
  have h1 := Real.exp_bound' (show 0≤u/2 by positivity) (show u/2≤1 by linarith) (by decide : 0<5)
  norm_num [sum_range_succ,Nat.factorial] at h1
  have h2 := mul_self_le_mul_self (exp_pos _).le h1
  rw [← exp_add,show u/2+u/2=u by ring] at h2
  linarith only [cert,h2]

private theorem logcap3 (x : ℝ) (h : 0<x) (g : x≤12) :
    (2*x+1)/(x^2+x+1) ≤ 1-log x/3 := by
  have t : log x ≤ 3*(x-1)*x/(x^2+x+1) := by
    rcases le_total x 1 with j|j
    · refine le_trans (log_le_sub_one_of_pos h) ?_
      rw [le_div_iff₀ (by positivity)]
      linarith only [show 0≤(1-x)^3 from pow_nonneg (sub_nonneg.mpr j) _]
    have w := log3 (x-1) (by linarith) (by linarith)
    convert w using 2 <;> ring_nf
  rw [le_div_iff₀ (by positivity)] at t
  rw [div_le_iff₀ (by positivity)]
  linarith only [t]

private theorem logcap2 (x : ℝ) (h : 0<x) (g : x≤4) :
    (1+x)/(1+x^2) ≤ 1-log x/2 := by
  have t : log x ≤ 2*(x-1)*x/(x^2+1) := by
    rcases le_total x 1 with j|j
    · refine le_trans (log_le_sub_one_of_pos h) ?_
      rw [le_div_iff₀ (by positivity)]
      linarith only [show 0≤(1-x)^3 from pow_nonneg (sub_nonneg.mpr j) _]
    have w := log2 (x-1) (by linarith) (by linarith)
    convert w using 2 <;> ring_nf
  rw [le_div_iff₀ (by positivity)] at t
  rw [div_le_iff₀ (by positivity)]
  linarith only [t]

private theorem logcap7 (x : ℝ) (h : 0<x) (g : x≤11/4) :
    x-1 ≤ log (x^2-x+1) := by
  rcases le_total x 1 with j|j
  · have d : 0<x^2-x+1 := by nlinarith [sq_nonneg (x-1)]
    have t := log_le_sub_one_of_pos (inv_pos.mpr d)
    rw [log_inv,← one_div,le_sub_iff_add_le,le_div_iff₀ d] at t
    apply le_of_mul_le_mul_right _ d
    linarith only [t,show 0≤(1-x)^3 from pow_nonneg (sub_nonneg.mpr j) _]
  have w := log7 (x-1) (by linarith) (by linarith)
  convert w using 2; ring_nf
theorem ex843 (a b c d e f : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (he : 0<e) (hf : 0<f) (h : a*b*c*d*e*f=1) : (2*a+1)/(a^2+a+1)+(2*b+1)/(b^2+b+1)+(2*c+1)/(c^2+c+1)+(2*d+1)/(d^2+d+1)+(2*e+1)/(e^2+e+1)+(2*f+1)/(f^2+f+1) ≤ 6 := by
  have u := congrArg log h
  rw [log_one] at u
  repeat rw [log_mul (by positivity) (by positivity)] at u
  have low (x : ℝ) (hx : 0<x) : (2*x+1)/(x^2+x+1) ≤ 7/6 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (14*x-5)]
  have big (x : ℝ) (hx : 0<x) (hg : 12≤x) : (2*x+1)/(x^2+x+1) ≤ 1/6 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rcases le_total a (12:ℝ) with ea|ea
  case inr => linarith only [u,big a ha ea,low b hb,low c hc,low d hd,low e he,low f hf]
  rcases le_total b (12:ℝ) with eb|eb
  case inr => linarith only [u,low a ha,big b hb eb,low c hc,low d hd,low e he,low f hf]
  rcases le_total c (12:ℝ) with ec|ec
  case inr => linarith only [u,low a ha,low b hb,big c hc ec,low d hd,low e he,low f hf]
  rcases le_total d (12:ℝ) with ed|ed
  case inr => linarith only [u,low a ha,low b hb,low c hc,big d hd ed,low e he,low f hf]
  rcases le_total e (12:ℝ) with ee|ee
  case inr => linarith only [u,low a ha,low b hb,low c hc,low d hd,big e he ee,low f hf]
  rcases le_total f (12:ℝ) with ef|ef
  case inr => linarith only [u,low a ha,low b hb,low c hc,low d hd,low e he,big f hf ef]
  linarith only [u,logcap3 a ha ea,logcap3 b hb eb,logcap3 c hc ec,logcap3 d hd ed,logcap3 e he ee,logcap3 f hf ef]
theorem ex844 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (h : a*b*c*d=1) : (1+a)/(1+a^2)+(1+b)/(1+b^2)+(1+c)/(1+c^2)+(1+d)/(1+d^2) ≤ 4 := by
  have u := congrArg log h
  rw [log_one] at u
  repeat rw [log_mul (by positivity) (by positivity)] at u
  have low (x : ℝ) (hx : 0<x) : (1+x)/(1+x^2) ≤ 21/17 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (42*x-17)]
  have big (x : ℝ) (hx : 0<x) (hg : 4≤x) : (1+x)/(1+x^2) ≤ 5/17 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rcases le_total a (4:ℝ) with ea|ea
  case inr => linarith only [u,big a ha ea,low b hb,low c hc,low d hd]
  rcases le_total b (4:ℝ) with eb|eb
  case inr => linarith only [u,low a ha,big b hb eb,low c hc,low d hd]
  rcases le_total c (4:ℝ) with ec|ec
  case inr => linarith only [u,low a ha,low b hb,big c hc ec,low d hd]
  rcases le_total d (4:ℝ) with ed|ed
  case inr => linarith only [u,low a ha,low b hb,low c hc,big d hd ed]
  linarith only [u,logcap2 a ha ea,logcap2 b hb eb,logcap2 c hc ec,logcap2 d hd ed]
theorem ex846 (a b c d e f g : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (he : 0<e) (hf : 0<f) (hg : 0<g) (h : a+b+c+d+e+f+g=7) : 1 ≤ (a^2-a+1)*(b^2-b+1)*(c^2-c+1)*(d^2-d+1)*(e^2-e+1)*(f^2-f+1)*(g^2-g+1) := by
  have p (x : ℝ) : 0<x^2-x+1 := by nlinarith [sq_nonneg (x-1)]
  have u : 0 ≤ log (93/16)+6*log (3/4) := by
    rw [show (6:ℝ)=↑(6:ℕ) by norm_num,← log_pow,← log_mul (by norm_num) (by norm_num)]
    exact log_nonneg (by norm_num)
  have pa := p a
  have pb := p b
  have pc := p c
  have pd := p d
  have pe := p e
  have pf := p f
  have pg := p g
  apply (log_le_log_iff (by norm_num) (by positivity)).mp
  rw [log_one]
  repeat rw [log_mul (by positivity) (by positivity)]
  have low (x : ℝ) : log (3/4) ≤ log (x^2-x+1) :=
    log_le_log (by norm_num) (by nlinarith [sq_nonneg (x-1/2)])
  have big (x : ℝ) (hx : 11/4≤x) : log (93/16) ≤ log (x^2-x+1) :=
    log_le_log (by norm_num) (by nlinarith)
  rcases le_total a (11/4:ℝ) with ea|ea
  case inr => linarith only [u,big a ea,low b,low c,low d,low e,low f,low g]
  rcases le_total b (11/4:ℝ) with eb|eb
  case inr => linarith only [u,low a,big b eb,low c,low d,low e,low f,low g]
  rcases le_total c (11/4:ℝ) with ec|ec
  case inr => linarith only [u,low a,low b,big c ec,low d,low e,low f,low g]
  rcases le_total d (11/4:ℝ) with ed|ed
  case inr => linarith only [u,low a,low b,low c,big d ed,low e,low f,low g]
  rcases le_total e (11/4:ℝ) with ee|ee
  case inr => linarith only [u,low a,low b,low c,low d,big e ee,low f,low g]
  rcases le_total f (11/4:ℝ) with ef|ef
  case inr => linarith only [u,low a,low b,low c,low d,low e,big f ef,low g]
  rcases le_total g (11/4:ℝ) with eg|eg
  case inr => linarith only [u,low a,low b,low c,low d,low e,low f,big g eg]
  linarith only [h,logcap7 a ha ea,logcap7 b hb eb,logcap7 c hc ec,logcap7 d hd ed,logcap7 e he ee,logcap7 f hf ef,logcap7 g hg eg]

theorem ex845 (a b c d e f : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (he : 0<e) (hf : 0<f) (h : a*b*c*d*e*f=1) :
    (a-1)/(a^2+a+1)+(b-1)/(b^2+b+1)+(c-1)/(c^2+c+1)+(d-1)/(d^2+d+1)+
    (e-1)/(e^2+e+1)+(f-1)/(f^2+f+1) ≤ 0 := by
  have aux (x : ℝ) (hx : 0<x) : (2*x⁻¹+1)/((x⁻¹)^2+x⁻¹+1)=1+(x-1)/(x^2+x+1) := by
    field_simp
    ring
  have r := ex843 a⁻¹ b⁻¹ c⁻¹ d⁻¹ e⁻¹ f⁻¹ (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by simp only [← mul_inv,h,inv_one])
  rw [aux a ha,aux b hb,aux c hc,aux d hd,aux e he,aux f hf] at r
  linarith only [r]


private theorem fourPos (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (a b c d e : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (he : 0≤e) :
    0 ≤ a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+e*y^4 := by positivity
private theorem nine (M : ℝ) (l : 1≤M) (h : M<9) :
    M*((9-M)/8)^3 ≤ 2 ∧
      M^2+8*((9-M)/8)^2 ≤ 1/M^2+8*(1/((9-M)/8)^2) := by
  have p : 0<M := by linarith
  have q : 0<9-M := by linarith
  have t : 0≤1024-M*(9-M)^3 ∧ 0≤ -M^4+18*M^3-89*M^2+128*M+72 := by
    rcases le_total M 4 with z|z
    · have w := fourPos (M-1) (4-M) (by linarith) (by linarith)
      constructor
      · linarith only [w 524 1571 1704 1088 512 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      · linarith only [w 56 152 399 512 128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    · have w := fourPos (M-4) (9-M) (by linarith) q.le
      constructor
      · linarith only [w 1024 4096 6144 2971 524 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      · linarith only [w 576 2384 1471 344 56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  constructor
  · linarith only [t.1]
  · field_simp
    all_goals try rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (sq_nonneg (M-1)) t.2]

private theorem tangent (x m : ℝ) (hx : 0<x) (hm : 0<m) (h : x*m^3≤2) :
    1/m^2-m^2-(2/m^3+2*m)*(x-m) ≤ 1/x^2-x^2 := by
  have p : 0≤(x-m)^2*(m+x*(2-x*m^3)) :=
    mul_nonneg (sq_nonneg _) (add_nonneg hm.le (mul_nonneg hx.le (sub_nonneg.mpr h)))
  field_simp
  all_goals try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg p (sq_nonneg m)]

theorem ex847_general (n : ℕ) (hn : 2≤n) (h9 : n≤9)
    (x : ℕ → ℝ) (hx : ∀ i,0<x i) (h : ∑ i ∈ range n,x i=(n:ℝ)) :
    (∑ i ∈ range n,x i^2) ≤ ∑ i ∈ range n,1/(x i)^2 := by
  obtain ⟨j,hj,mj⟩ := exists_max_image (range n) x (nonempty_range_iff.mpr (by omega))
  let M := x j
  let s := (range n).erase j
  have ns : s.card+1=n := by unfold s; rw [card_erase_add_one hj,card_range]
  have r : (s.card:ℝ)+1=n := by exact_mod_cast ns
  have k : (n:ℝ) ≤ 9 := by exact_mod_cast h9
  have e : M+(∑ i ∈ s,x i)=n := (add_sum_erase _ x hj).trans h
  have q : M<9 := by
    linarith only [e,k,sum_pos (s:=s) (fun i _ => hx i) (card_pos.mp (by omega))]
  have l : 1≤M := by
    have y := sum_le_sum (s:=range n) (fun i hi => mj i hi)
    rw [sum_const,card_range,nsmul_eq_mul,h] at y
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by exact_mod_cast (show 0<n by omega))
    rw [mul_one]
    exact y
  let m := (9-M)/8
  have hm : 0<m := by unfold m; linarith
  obtain ⟨g,w⟩ := nine M l q
  have p (i : ℕ) (hi : i∈s) : x i*m^3 ≤ 2 :=
    le_trans (mul_le_mul_of_nonneg_right (mj i (mem_of_mem_erase hi)) (by positivity)) g
  let u := 1/m^2-m^2
  let v := 2/m^3+2*m
  have z : u-v*(1-m)≤0 := by
    have a := tangent 1 m one_pos hm ((mul_le_mul_of_nonneg_right l (pow_nonneg hm.le 3)).trans g)
    unfold u v
    linarith only [a]
  have y := sum_le_sum (s:=s) (fun i hi => tangent _ _ (hx i) hm (p i hi))
  change (∑ i ∈ s,(u-v*(x i-m))) ≤ ∑ i ∈ s,(1/x i^2-x i^2) at y
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,sum_sub_distrib,sum_const,
    nsmul_eq_mul,sum_sub_distrib] at y
  have b : 8*m=9-M := by unfold m; ring
  have c : 8*u ≤ (∑ i ∈ s,1/x i^2)-(∑ i ∈ s,x i^2) := by
    have jz := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr k) z
    linear_combination y+jz+v*e-v*b-(u+v*m)*r
  rw [← add_sum_erase _ (fun i => x i^2) hj,← add_sum_erase _ (fun i => 1/x i^2) hj]
  change M^2+(∑ i ∈ s,x i^2) ≤ 1/M^2+(∑ i ∈ s,1/x i^2)
  unfold u m at c
  linarith only [c,w]

theorem ex847 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : a+b+c+d=4) : a^2+b^2+c^2+d^2 ≤ 1/a^2+1/b^2+1/c^2+1/d^2 := by
  let x := fun i : ℕ => if i=0 then a else if i=1 then b else if i=2 then c else d
  have p (i : ℕ) : 0<x i := by unfold x; split_ifs <;> assumption
  have g := ex847_general 4 (by decide) (by decide) x p (by norm_num [x,sum_range_succ]; exact h)
  norm_num [x,sum_range_succ] at g
  simpa only [one_div] using g

theorem ex831 (a b c : ℝ) (h : a^2+b^2+c^2=3) :
    a^3*(b+c)+b^3*(c+a)+c^3*(a+b)≤6 := by
  have p (x y : ℝ) : 0≤(x-y)^2*(x^2-x*y+y^2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (x-y)])
  linarith only [p a b,p b c,p c a,congrArg (fun t : ℝ => t^2) h]

theorem ex831_four (a b c d : ℝ) (h : a^2+b^2+c^2+d^2=4) :
    a^3*(b+c+d)+b^3*(c+d+a)+c^3*(d+a+b)+d^3*(a+b+c)≤12 := by
  have p (x y : ℝ) : 0≤(x-y)^4 := by positivity
  linarith only [p a b,p a c,p a d,p b c,p b d,p c d,congrArg (fun t : ℝ => t^2) h]

theorem ex831_large (n : ℝ) (hn : 5≤n) :
    let t := √(n/(n+3))
    (2*t)^2+(n-1)*t^2=n ∧
      n*(n-1)<(2*t)^3*((n-1)*t)+(n-1)*t^3*(2*t+(n-2)*t) := by
  intro t
  have q : 0<n := by linarith
  have e : t^2=n/(n+3) := sq_sqrt (by positivity)
  constructor
  · rw [mul_pow,e]
    field_simp
    ring
  · have w : t^4=(n/(n+3))^2 := by rw [show t^4=(t^2)^2 by ring,e]
    rw [show (2*t)^3*((n-1)*t)+(n-1)*t^3*(2*t+(n-2)*t)=(n-1)*(8+n)*t^4 by ring,w]
    field_simp
    have l : 0<n-1 := by linarith
    have k : 0<2*n-9 := by linarith
    rw [lt_div_iff₀ (by positivity)]
    linarith only [mul_pos l k,mul_pos q (mul_pos l k),k]

private theorem t836 (x d S : ℝ) (hx : 0≤x) (hd : 0<d) (hS : 0<S) (e : x^2+d=S^2) :
    3*√3*x^2 ≤ 2*S^3*(x/d) := by
  rw [← mul_div_assoc,le_div_iff₀ hd]
  have u := sq_sqrt (show (0:ℝ)≤3 by norm_num)
  linarith only [show 0≤x*(√3*x-S)^2*(√3*x+2*S) by positivity,
    congrArg (fun t : ℝ => t*(√3*x^4)) u,congrArg (fun t : ℝ => t*(3*√3*x^2)) e]
theorem ex836 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (A : 0<b^2+c^2+d^2) (B : 0<c^2+d^2+a^2) (C : 0<d^2+a^2+b^2) (D : 0<a^2+b^2+c^2) :
    3*√3/2*(1/√(a^2+b^2+c^2+d^2)) ≤
      a/(b^2+c^2+d^2)+b/(c^2+d^2+a^2)+c/(d^2+a^2+b^2)+d/(a^2+b^2+c^2) := by
  let S := √(a^2+b^2+c^2+d^2)
  have e : S^2=a^2+b^2+c^2+d^2 := sq_sqrt (by positivity)
  have hS : 0<S := sqrt_pos.mpr (by linarith [sq_nonneg d])
  change 3*√3/2*(1/S) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ hS]
  apply le_of_mul_le_mul_left _ (show 0<S^2 by positivity)
  linarith only [t836 a _ S ha A hS (by linarith),t836 b _ S hb B hS (by linarith),
    t836 c _ S hc C hS (by linarith),t836 d _ S hd D hS (by linarith),
    congrArg (fun t : ℝ => t*√3) e]
private theorem p837 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ 2*(a^3+b^3+c^3)*(1*((a^3)*((c^3+a^3))*((a^3+b^3)) + (b^3)*((a^3+b^3))*((b^3+c^3)) + (c^3)*((b^3+c^3))*((c^3+a^3)))-(2)*(((b^3+c^3)) * ((c^3+a^3)) * ((a^3+b^3))))+3*a*b*c*(((b^3+c^3)) * ((c^3+a^3)) * ((a^3+b^3))) := by
  exact sort3 (fun a b c => 2*(a^3+b^3+c^3)*(1*((a^3)*((c^3+a^3))*((a^3+b^3)) + (b^3)*((a^3+b^3))*((b^3+c^3)) + (c^3)*((b^3+c^3))*((c^3+a^3)))-(2)*(((b^3+c^3)) * ((c^3+a^3)) * ((a^3+b^3))))+3*a*b*c*(((b^3+c^3)) * ((c^3+a^3)) * ((a^3+b^3))))
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc


theorem ex837 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    2 ≤ a/(b+c)+b/(c+a)+c/(a+b)+3*(a*b*c)^((3:ℝ)⁻¹)/(2*(a+b+c)) := by
  let x := a^((3:ℝ)⁻¹)
  let y := b^((3:ℝ)⁻¹)
  let z := c^((3:ℝ)⁻¹)
  have ex : x^3=a := Real.rpow_inv_natCast_pow ha (by decide : (3:ℕ)≠0)
  have ey : y^3=b := Real.rpow_inv_natCast_pow hb (by decide : (3:ℕ)≠0)
  have ez : z^3=c := Real.rpow_inv_natCast_pow hc (by decide : (3:ℕ)≠0)
  have g := p837 x y z (rpow_nonneg ha _) (rpow_nonneg hb _) (rpow_nonneg hc _)
  rw [ex,ey,ez] at g
  have h : 0<a+b+c := by linarith
  rw [Real.mul_rpow (mul_nonneg ha hb) hc,Real.mul_rpow ha hb]
  change 2 ≤ a/(b+c)+b/(c+a)+c/(a+b)+3*(x*y*z)/(2*(a+b+c))
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [g]

theorem ex839 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    1/2 ≤ a*b*c/((d+a)*(d+b)*(d+c))+b*c*d/((a+b)*(a+c)*(a+d))+
      c*d*a/((b+c)*(b+d)*(b+a))+d*a*b/((c+d)*(c+a)*(c+b)) := by
  have g := sort4 (fun a b c d => 2*(a*b*c*(a+b)*(a+c)*(b+c)+a*b*d*(a+b)*(a+d)*(b+d)+a*c*d*(a+c)*(a+d)*(c+d)+b*c*d*(b+c)*(b+d)*(c+d))-(a+b)*(a+c)*(a+d)*(b+c)*(b+d)*(c+d)) (by intros; ring) (by intros; ring) (by intros; ring)
    (by intros; ring_nf; positivity) a b c d ha.le hb.le hc.le hd.le
  dsimp only at g
  apply le_of_mul_le_mul_left _ (show 0<(a+b)*(a+c)*(a+d)*(b+c)*(b+d)*(c+d) by positivity)
  have m (A B C D : ℝ) (p : 0<A) (q : 0<B) (r : 0<C) (t : 0<D) :
      (A+B)*(A+C)*(A+D)*(B+C)*(B+D)*(C+D)*(A*B*C/((D+A)*(D+B)*(D+C))) =
      A*B*C*(A+B)*(A+C)*(B+C) := by
    rw [add_comm D A,add_comm D B,add_comm D C]
    field_simp
    ring
  let P := (a+b)*(a+c)*(a+d)*(b+c)*(b+d)*(c+d)
  have p (x y z u : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) (hu : 0<u)
      (e : P=(x+y)*(x+z)*(x+u)*(y+z)*(y+u)*(z+u)) :
      P*(x*y*z/((u+x)*(u+y)*(u+z)))=x*y*z*(x+y)*(x+z)*(y+z) := by
    rw [e]; exact m x y z u hx hy hz hu
  have f (x y z u : ℝ) : P*(x+y+z+u)=P*x+P*y+P*z+P*u := by ring
  rw [f,p a b c d ha hb hc hd rfl,p b c d a hb hc hd ha (by unfold P; ring),
    p c d a b hc hd ha hb (by unfold P; ring),p d a b c hd ha hb hc (by unfold P; ring)]
  linarith only [g]

theorem schur11 (a b c k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hk : 0≤k) :
    0 ≤ a^k*(a-b)*(a-c)+b^k*(b-a)*(b-c)+c^k*(c-a)*(c-b) := by
  have aux (x y z : ℝ) (u : 0≤z) (v : z≤y) (w : y≤x) :
      0 ≤ x^k*(x-y)*(x-z)+y^k*(y-x)*(y-z)+z^k*(z-x)*(z-y) := by
    linarith only [show 0 ≤ (x^k-y^k)*(x-y)*(y-z) from
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (rpow_le_rpow (u.trans v) w hk)) (sub_nonneg.mpr w)) (sub_nonneg.mpr v),
      mul_nonneg (rpow_nonneg ((u.trans v).trans w) k) (sq_nonneg (x-y)),
      mul_nonneg (mul_nonneg (rpow_nonneg u k) (sub_nonneg.mpr (v.trans w))) (sub_nonneg.mpr v)]
  rcases le_total a b with h|h
  · rcases le_total b c with j|j
    · linarith only [aux c b a ha h j]
    rcases le_total a c with l|l
    · linarith only [aux b c a ha l j]
    linarith only [aux b a c hc l h]
  rcases le_total a c with j|j
  · linarith only [aux c a b hb h j]
  rcases le_total b c with l|l
  · linarith only [aux a c b hb l j]
  exact aux a b c hc l h

theorem no_fixed_k (k : ℝ) (hk : 0<k) :
    ∃ a : ℝ, 0<a ∧ a^6+1+1+k*a^2 < a^5*(1+1)+(1+a)+(a+1) := by
  let a := 1/(k+1)
  have ha : 0<a := by unfold a; positivity
  have l : a≤1 := by unfold a; rw [div_le_iff₀ (by positivity)]; linarith
  have e : a*(k+1)=1 := one_div_mul_cancel (by positivity)
  refine ⟨a,ha,?_⟩
  linarith only [congrArg (fun w : ℝ => w*a) e,ha,
    mul_nonneg (show 0≤a^5 by positivity) (sub_nonneg.mpr l),
    show 0≤a^5 by positivity,sq_nonneg a]

theorem sixth (a b c : ℝ) :
    2/3*(a^5*(b+c)+b^5*(c+a)+c^5*(a+b)) ≤ a^6+b^6+c^6+a^2*b^2*c^2 := by
  have q (x y : ℝ) : 0 ≤ x^4*(x-y)^2 := by positivity
  linarith only [ex721 (a^2) (b^2) (c^2) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _),
    q a b,q b a,q a c,q c a,q b c,q c b]

theorem ex827_note (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : a+b+c=1) (i : a≤b+c) (j : b≤c+a) (k : c≤a+b) :
    (a*b + b*c + c*a)/((a^2*b^2 + b^2*c^2 + c^2*a^2)+19/8*a*b*c) ≤ 8*(a^2 + b^2 + c^2) := by
  let F := fun a b c : ℝ => 8*(a^2 + b^2 + c^2)*((a^2*b^2 + b^2*c^2 + c^2*a^2)+19/8*(a+b+c)*a*b*c)-(a*b + b*c + c*a)*(a+b+c)^4
  have q := sort3 (fun x y z => F (y+z) (z+x) (x+y))
    (by intros; unfold F; ring) (by intros; unfold F; ring) (by intros; unfold F; ring_nf; positivity)
    ((b+c-a)/2) ((c+a-b)/2) ((a+b-c)/2) (by linarith) (by linarith) (by linarith)
  have r : 0 ≤ F a b c := by
    dsimp only at q
    convert q using 2 <;> ring
  unfold F at r
  rw [h] at r
  rw [div_le_iff₀ (by positivity)]
  linarith only [r]


end PartB8

#print axioms PartB8.ex721
#print axioms PartB8.ex811
#print axioms PartB8.ex821
#print axioms PartB8.ex827
#print axioms PartB8.ex828
#print axioms PartB8.ex832
#print axioms PartB8.ex813
#print axioms PartB8.ex814
#print axioms PartB8.ex824
#print axioms PartB8.ex833
#print axioms PartB8.ex834
#print axioms PartB8.ex835
#print axioms PartB8.ex838
#print axioms PartB8.nonneg823
#print axioms PartB8.ex823
#print axioms PartB8.nonneg826
#print axioms PartB8.ex826
#print axioms PartB8.nonneg841
#print axioms PartB8.ex841
#print axioms PartB8.nonneg842
#print axioms PartB8.ex842
#print axioms PartB8.ex812
#print axioms PartB8.ex815
#print axioms PartB8.ex816
#print axioms PartB8.ex822
#print axioms PartB8.ex825
#print axioms PartB8.ex843
#print axioms PartB8.ex844
#print axioms PartB8.ex846
#print axioms PartB8.ex845
#print axioms PartB8.ex847_general
#print axioms PartB8.ex847
#print axioms PartB8.ex831
#print axioms PartB8.ex831_four
#print axioms PartB8.ex831_large
#print axioms PartB8.ex836
#print axioms PartB8.ex837
#print axioms PartB8.ex839
#print axioms PartB8.schur11
#print axioms PartB8.no_fixed_k
#print axioms PartB8.sixth
#print axioms PartB8.ex827_note
