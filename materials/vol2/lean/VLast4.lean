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
namespace VLast4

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

theorem ex547 (a b c r s : ℝ) (hq : 0 ≤ a*b+b*c+c*a)
    (hr : r^3=(a^2+1)*(b^2+1)*(c^2+1)) (hs : s^4=a*b+b*c+c*a) : 3*r ≥ 4*s := by
  let P := (a^2+1)*(b^2+1)*(c^2+1)
  have hp : 0<P := by dsimp [P]; positivity
  have hr' : 0 < r := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) h
    dsimp [P] at hp
    linarith only [hr,hn,hp]
  let X := |a|
  let Y := |b|
  let Z := |c|
  let D := (X+Y)*(Y+Z)*(Z+X)
  let Q := X*Y+Y*Z+Z*X
  have hx : 0≤X := abs_nonneg a
  have hy : 0≤Y := abs_nonneg b
  have hz : 0≤Z := abs_nonneg c
  have hu : a*b+b*c+c*a ≤ Q := by
    dsimp [Q,X,Y,Z]
    simp only [← abs_mul]
    exact add_le_add (add_le_add (le_abs_self _) (le_abs_self _)) (le_abs_self _)
  have hsq := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have pair (x y : ℝ) : 8*√3*(x+y) ≤ 9*((x^2+1)*(y^2+1)) := by
    have h (p q : ℝ) : 8*(p+q) ≤ (p^2+3)*(q^2+3) := by
      linarith only [sq_nonneg (p*q-1),sq_nonneg (p-1),sq_nonneg (q-1),sq_nonneg (p+q-2)]
    have hh := h (√3*x) (√3*y)
    rw [mul_pow,mul_pow,hsq] at hh
    linarith only [hh]
  have hpair : 2^9*3*√3*D ≤ 3^6*P^2 := by
    have h := mul_le_mul (mul_le_mul (pair X Y) (pair Y Z) (by positivity) (by positivity))
      (pair Z X) (by positivity) (by positivity)
    convert h using 1
    · dsimp [D]
      linear_combination -512*√3*(X+Y)*(Y+Z)*(Z+X)*hsq
    · dsimp [P,X,Y,Z]
      simp only [sq_abs]
      ring
  have hD : 64*Q^3 ≤ 27*D^2 := by
    let G := fun x y z : ℝ => 27*((x+y)*(y+z)*(z+x))^2-64*(x*y+y*z+z*x)^3
    change 64*Q^3 ≤ 27*D^2
    rw [← sub_nonneg]
    apply cyclicGap G _ _ _ X Y Z hx hy hz
    · intro u v w; dsimp [G]; ring
    · intro x y z h1 h2 h3; dsimp [G]; ring_nf; positivity
    · intro x y z h1 h2 h3; dsimp [G]; ring_nf; positivity
  by_contra! hn
  have hl := pow_lt_pow_left₀ hn (show 0 ≤ 3*r by positivity) (by decide : 12 ≠ 0)
  have hpow : (4*s)^12 ≤ (3*r)^12 := by
    calc
      _ = 4^12*(a*b+b*c+c*a)^3 := by rw [← hs]; ring
      _ ≤ 4^12*Q^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hu _) (by norm_num)
      _ ≤ (2^9*3*√3*D)^2 := by
        rw [mul_pow,mul_pow,hsq]
        linarith only [hD]
      _ ≤ (3^6*P^2)^2 := pow_le_pow_left₀ (by dsimp [D]; positivity) hpair _
      _ = _ := by dsimp [P]; rw [← hr]; ring
  exact (not_le_of_gt hl) hpow

end VLast4

#print axioms VLast4.ex547
