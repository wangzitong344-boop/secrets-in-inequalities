import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 50000000
namespace PartD83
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

private theorem p83 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ 3*(a+b+c)^3-64*a*b*c := by
  exact sort3 (fun a b c => 3*(a+b+c)^3-64*a*b*c)
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc


private theorem quad83 (x y z t : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (ht : 0≤t)
    (p : x+y≤3) (q : x+z≤3) (r : x+t≤3) (u : y+z≤3) (v : y+t≤3) (w : z+t≤3)
    (e : x+y+z+t+(x^2+y^2+z^2+t^2)≤8) :
    1/(5-x)+1/(5-y)+1/(5-z)+1/(5-t)≤1 := by
  let A := fun i : ℝ => (1-i)*(i+2)
  let B := fun i : ℝ => 1/((5-i)*(i+2))
  have pair (i j : ℝ) (pi : 0 ≤ i) (pj : 0≤j) (hij : i+j≤3) :
      0≤(A i-A j)*(B i-B j) := by
    have a : 0<5-i := by linarith
    have b : 0<5-j := by linarith
    unfold A B
    rw [div_sub_div _ _ (by positivity) (by positivity),← mul_div_assoc]
    apply div_nonneg _ (by positivity)
    linarith only [mul_nonneg (show 0 ≤ (i-j)^2*(1+i+j) by positivity)
      (show 0 ≤ 3-i-j by linarith)]
  have id (i : ℝ) (pi : 0 ≤ i) (hi : i≤3) : A i*B i=1-4*(1/(5-i)) := by
    have a : 0<5-i := by linarith
    unfold A B
    field_simp
    ring
  have l : 0≤A x+A y+A z+A t := by unfold A; linarith only [e]
  have m : 0≤B x+B y+B z+B t := by
    unfold B
    have a : 0<5-x := by linarith
    have b : 0<5-y := by linarith
    have c : 0<5-z := by linarith
    have d : 0<5-t := by linarith
    positivity
  linarith only [mul_nonneg l m,pair _ _ hx hy p,pair _ _ hx hz q,pair _ _ hx ht r,
    pair _ _ hy hz u,pair _ _ hy ht v,pair _ _ hz ht w,id x hx (by linarith),
    id y hy (by linarith),id z hz (by linarith),id t ht (by linarith)]

theorem q83 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (h : a+b+c+d=4) :
    1/(5-a*b*c)+1/(5-b*c*d)+1/(5-c*d*a)+1/(5-d*a*b)≤1 := by
  have g := sort4 (fun a b c d => (a+b+c+d)^6-8*(a+b+c+d)^3*(a*b*c+b*c*d+c*d*a+d*a*b)-512*((a*b*c)^2+(b*c*d)^2+(c*d*a)^2+(d*a*b)^2)) (by intros; ring) (by intros; ring)
    (by intros; ring) (by intros; ring_nf; positivity) a b c d ha hb hc hd
  dsimp only at g
  rw [h] at g
  have pair (x y z t : ℝ) (p : 0≤x) (q : 0≤y) (r : 0≤z) (u : 0≤t)
      (e : x+y+z+t=4) : x*y*z+y*z*t≤3 := by
    have l := p83 y z (x+t) q r (add_nonneg p u)
    rw [show y+z+(x+t)=4 by linarith] at l
    linarith only [l]
  apply quad83 _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)
  · linarith only [pair a b c d ha hb hc hd (by linarith)]
  · linarith only [pair b a c d hb ha hc hd (by linarith)]
  · linarith only [pair c a b d hc ha hb hd (by linarith)]
  · linarith only [pair b c d a hb hc hd ha (by linarith)]
  · linarith only [pair c b d a hc hb hd ha (by linarith)]
  · linarith only [pair c a d b hc ha hd hb (by linarith)]
  · linarith only [g]


end PartD83

#print axioms PartD83.ex721
#print axioms PartD83.q83
