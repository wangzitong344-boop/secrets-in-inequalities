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
namespace V2AH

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

private noncomputable def D (a b c : ℝ) := (a-b)^2+(b-c)^2+(c-a)^2
private noncomputable def G (k a b c : ℝ) :=
  2*D a b c*(a+b)*(b+c)*(c+a)-k*(a-b)*(a-c)*(b-c)*(a*b+b*c+c*a)
private noncomputable def t := √(3+2*√3)
noncomputable def K := 4*√3*t
private theorem ht : t^2=3+2*√3 := sq_sqrt (by positivity)
private theorem ht1 : 1<t := by
  have j : 0≤t := by unfold t; positivity
  nlinarith only [j,ht,sqrt_nonneg 3]
private theorem ident (a b : ℝ) :
    2*D a b 0*(a+b)-K*(a-b)*a*b =
      (a+b-t*(a-b))^2*(a+b+(2-√3)*t*(a-b)) := by
  have e := sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have p : (2-√3)*t^2=√3 := by rw [ht]; linarith only [e]
  have q : (2*√3-3)*t^2=3 := by rw [ht]; linarith only [e]
  unfold D K
  linear_combination -(a-b)^3*t*p - (a-b)^2*(a+b)*q
private theorem base (k : ℝ) (hk : k≤K) (a b z : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hz : 0≤z) (hab : b≤a) : 0≤G k (a+z) (b+z) z := by
  have hr : 0≤2-√3 := by nlinarith [sq_sqrt (show (0:ℝ)≤3 by norm_num)]
  have h : 0≤a-b := sub_nonneg.mpr hab
  have t0 : 0≤t := by unfold t; positivity
  have p : 0≤2*D a b 0*(a+b)-K*(a-b)*a*b := by rw [ident]; positivity
  have m : 0≤2*D a b 0*(a+b)-k*(a-b)*a*b := by
    linarith only [p,mul_le_mul_of_nonneg_right hk (by positivity : 0≤(a-b)*a*b)]
  let Q := (a+z)*(b+z)+(b+z)*z+z*(a+z)
  have q : 0≤Q := by unfold Q; positivity
  have f := mul_nonneg m q
  unfold Q D at f
  have u : 0≤(a+b+2*z)*(b+2*z)*(a+2*z)-
      (a+b)*((a+z)*(b+z)+(b+z)*z+z*(a+z)) := by ring_nf; positivity
  have v := mul_nonneg u (by unfold D; positivity : 0≤D a b 0)
  unfold D at v
  unfold G D
  linear_combination f+2*v
private theorem relate (k a b c : ℝ) (hx : 0<a+b) (hy : 0<b+c) (hz : 0<c+a)
    (hq : 0<a*b+b*c+c*a) :
    k*(a/(a+b)+b/(b+c)+c/(c+a)-3/2) ≤ ((a-b)^2+(b-c)^2+(c-a)^2)/(a*b+b*c+c*a)
    ↔ 0≤G k a b c := by
  unfold G D
  field_simp
  try rw [div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith only [h]
theorem q21 (k : ℝ) : (∀ a b c : ℝ, 0≤a → 0≤b → 0≤c → 0<a*b+b*c+c*a →
    k*(a/(a+b)+b/(b+c)+c/(c+a)-3/2) ≤ ((a-b)^2+(b-c)^2+(c-a)^2)/(a*b+b*c+c*a))
    ↔ -K≤k ∧ k≤K := by
  constructor
  · intro f
    have bound (x : ℝ) (g : 0≤G x (t+1) (t-1) 0) : x≤K := by
      have i := ident (t+1) (t-1)
      rw [show t+1+(t-1)-t*(t+1-(t-1))=0 by ring] at i
      have hw : 0<t-1 := by linarith [ht1]
      have hp : 0<t+1 := by linarith [ht1]
      apply le_of_mul_le_mul_right _ (show 0<2*(t+1)*(t-1) by positivity)
      apply le_of_mul_le_mul_right _ (show 0<(t+1)*(t-1) by positivity)
      unfold G D at g
      unfold D at i
      linarith only [g,congrArg (fun h : ℝ => h*((t+1)*(t-1))) i]
    have hw : 0<t-1 := by linarith [ht1]
    have hp : 0<t+1 := by linarith [ht1]
    have j (a b : ℝ) (ha : 0<a) (hb : 0<b) : 0≤G k a b 0 :=
      (relate _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)).mp
        (f a b 0 ha.le hb.le le_rfl (by positivity))
    have y : 0≤G (-k) (t+1) (t-1) 0 := by
      convert j (t-1) (t+1) hw hp using 1
      unfold G D
      ring
    exact ⟨by linarith [bound (-k) y],bound k (j _ _ hp hw)⟩
  rintro ⟨i,j⟩ a b c ha hb hc hq
  have hx : 0<a+b := by by_contra! e; rw [show a=0 by linarith,show b=0 by linarith] at hq; linarith
  have hy : 0<b+c := by by_contra! e; rw [show b=0 by linarith,show c=0 by linarith] at hq; linarith
  have hz : 0<c+a := by by_contra! e; rw [show c=0 by linarith,show a=0 by linarith] at hq; linarith
  apply (relate k a b c hx hy hz hq).mpr
  apply cyclicGap (G k) _ _ _ a b c ha hb hc
  · intros; unfold G D; ring
  · intro x y z hx hy hz
    exact base k j (x+y) y z (by positivity) hy hz (by linarith)
  · intro x y z hx hy hz
    convert base (-k) (by linarith) (x+y) y z (by positivity) hy hz (by linarith) using 1
    unfold G D
    ring
end V2AH

#print axioms V2AH.q21
