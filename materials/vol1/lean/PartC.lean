import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
namespace PartC
open Real Finset

-- p.111 | 第9章 第3题
theorem q3 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a^2+b^2+c^2=3) :
    a/(a^2+2*b+3)+b/(b^2+2*c+3)+c/(c^2+2*a+3) ≤ 1/2 := by
  let s := a+b+c+3
  have hs : 0 < s := by unfold s; positivity
  have aux (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      2*s^2*(x/(x^2+2*y+3)) ≤ s^2-4*s*(y+1)+4*(y+1)*(x+y+1) := by
    have m : 2*(x/(x^2+2*y+3)) ≤ x/(x+y+1) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_nonneg hx.le (sq_nonneg (x-1))]
    rw [mul_comm 2, mul_assoc]
    refine (mul_le_mul_of_nonneg_left m (sq_nonneg s)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg (show 0 ≤ y+1 by positivity) (sq_nonneg (s-2*(x+y+1)))]
  apply le_of_mul_le_mul_left _ (show 0 < 2*s^2 by positivity)
  have u := aux a b ha hb
  have v := aux b c hb hc
  have w := aux c a hc ha
  unfold s at *
  linarith only [h,u,v,w]

-- p.111 | 第3题原印式
theorem q3print (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a^2+b^2+c^2=3) :
    a/(a^2+2*a+3)+b/(b^2+2*b+3)+c/(c^2+2*c+3) ≤ 1/2 := by
  have aux (x : ℝ) (hx : 0 < x) : x/(x^2+2*x+3) ≤ (x^2+5)/36 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (show 0 ≤ x^2+4*x+15 by positivity) (sq_nonneg (x-1))]
  linarith [aux a ha, aux b hb, aux c hc]

-- p.115 | 第9章 第12题
theorem q12 (x y z : ℝ) (h : x ≠ y) (i : y ≠ z) (j : z ≠ x) :
    1 ≤ x^2/(x-y)^2+y^2/(y-z)^2+z^2/(z-x)^2 := by
  have hx := sub_ne_zero.mpr h
  have hy := sub_ne_zero.mpr i
  have hz := sub_ne_zero.mpr j
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (x^2*y+y^2*z+z^2*x-3*x*y*z)]

-- p.116 | 第9章 第13题
theorem q13 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a+b+c+d=3) : a*b*(b+c)+b*c*(c+d)+c*d*(d+a)+d*a*(a+b) ≤ 4 := by
  have aux (x y : ℝ) (hx : 0 ≤ x) (hxy : x+y=3) : x^2*y ≤ 4 := by
    linarith only [mul_nonneg (show 0 ≤ x+1 by positivity) (sq_nonneg (x-2)), congrArg (fun z => x^2*z) hxy]
  rcases le_total (a+c) (b+d) with j | j
  · linarith only [aux (b+d) (a+c) (by positivity) (by linarith),
      mul_nonneg (show 0 ≤ b*c+d*a by positivity) (sub_nonneg.mpr j)]
  · linarith only [aux (a+c) (b+d) (by positivity) (by linarith),
      mul_nonneg (show 0 ≤ a*b+c*d by positivity) (sub_nonneg.mpr j)]

-- p.123 | 第9章 第24题
theorem q24 (a b c d : ℝ) (h : (1+a^2)*(1+b^2)*(1+c^2)*(1+d^2)=16) :
    -3 ≤ a*b+b*c+c*d+d*a+a*c+b*d-a*b*c*d ∧ a*b+b*c+c*d+d*a+a*c+b*d-a*b*c*d ≤ 5 := by
  have u := sq_nonneg (a+b+c+d-a*b*c-b*c*d-c*d*a-d*a*b)
  constructor <;> nlinarith only [h,u,sq_nonneg (a*b+b*c+c*d+d*a+a*c+b*d-a*b*c*d+3),
    sq_nonneg (a*b+b*c+c*d+d*a+a*c+b*d-a*b*c*d-5)]

-- p.124 | 第9章 第25题
theorem q25 (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a*b*c*d=1) : 1 ≤ 1/(1+a)^2+1/(1+b)^2+1/(1+c)^2+1/(1+d)^2 := by
  have aux (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 1/(1+x*y) ≤ 1/(1+x)^2+1/(1+y)^2 := by
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [sq_nonneg (x*y-1),mul_nonneg (mul_nonneg hx.le hy.le) (sq_nonneg (x-y))]
  have e : 1/(1+a*b)+1/(1+c*d) = 1 := by field_simp; linarith
  linarith only [e,aux a b ha hb,aux c d hc hd]

-- p.126 | 第9章 第28题
theorem q28 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    2*(a*b+b*c+c*a) ≤ a^2+b^2+c^2+2*a*b*c+1 := by
  have aux (x y z : ℝ) (hz : 0 ≤ z) (h : z ≤ 1) :
      2*(x*y+y*z+z*x) ≤ x^2+y^2+z^2+2*x*y*z+1 := by
    linarith only [sq_nonneg (z-1), mul_nonneg hz (add_nonneg (sq_nonneg (x-1)) (sq_nonneg (y-1))),
      mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (x-y))]
  rcases le_total a 1 with u | u
  · linarith only [aux b c a ha u]
  rcases le_total b 1 with v | v
  · linarith only [aux c a b hb v]
  rcases le_total c 1 with w | w
  · exact aux a b c hc w
  linarith only [sq_nonneg (a-1),sq_nonneg (b-1),sq_nonneg (c-1),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)) (sub_nonneg.mpr w)]

-- p.127 | 第9章 第29题
theorem q29 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a^2+b^2+c^2=3) :
    3 ≤ 1/(2-a)+1/(2-b)+1/(2-c) := by
  have aux (x : ℝ) (hx : 0 < x) (i : x^2 ≤ 3) : (1+x^2)/2 ≤ 1/(2-x) := by
    rw [div_le_div_iff₀ (by positivity) (by nlinarith [sq_nonneg (x-2)])]
    linarith only [mul_nonneg hx.le (sq_nonneg (x-1))]
  linarith [aux a ha (by nlinarith),aux b hb (by nlinarith),aux c hc (by nlinarith)]

def gap6 (a b c : ℝ) := 9*(a^2 + b^2 + c^2)*((2*(a+b+c)+3*b) * (2*(b+c+a)+3*c) * (2*(c+a+b)+3*a)) - (a+b+c)^2*((2*(a+b+c)+3*a)*(2*(b+c+a)+3*c)*(2*(c+a+b)+3*a) + (2*(b+c+a)+3*b)*(2*(c+a+b)+3*a)*(2*(a+b+c)+3*b) + (2*(c+a+b)+3*c)*(2*(a+b+c)+3*b)*(2*(b+c+a)+3*c))
private theorem case6_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap6 (x+y+z) (y+z) z := by
  unfold gap6
  ring_nf
  positivity
private theorem case6_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap6 (y+z) (x+y+z) z := by
  unfold gap6
  ring_nf
  positivity
private theorem nonneg6 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap6 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap6 u v w := by
    rcases le_total v u with h | h
    · convert case6_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case6_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap6
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap6
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap6
      ring
-- p.112 | 第9章 第6题
theorem q6 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a+b+c=3) : ((2+a)/(2+b) + (2+b)/(2+c) + (2+c)/(2+a)) ≤ (a^2 + b^2 + c^2) := by
  have g := nonneg6 a b c ha.le hb.le hc.le
  unfold gap6 at g
  rw [show b+c+a=3 by linarith, show c+a+b=3 by linarith,h] at g
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith only [g]

def gap16 (a b c : ℝ) := (a+b+c)^2*((1)*(b^2+c^2)*(c^2+a^2) + (1)*(c^2+a^2)*(a^2+b^2) + (1)*(a^2+b^2)*(b^2+c^2)) - 10*((a^2+b^2) * (b^2+c^2) * (c^2+a^2))
private theorem case16_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap16 (x+y+z) (y+z) z := by
  unfold gap16
  ring_nf
  positivity
private theorem case16_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap16 (y+z) (x+y+z) z := by
  unfold gap16
  ring_nf
  positivity
private theorem nonneg16 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap16 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap16 u v w := by
    rcases le_total v u with h | h
    · convert case16_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case16_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap16
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap16
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap16
      ring
-- p.118 | 第9章 第16题
theorem q16 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : 0 < a^2+b^2) (hbc : 0 < b^2+c^2) (hca : 0 < c^2+a^2) (hs : 0 < a+b+c)  : 10/(a+b+c)^2 ≤ ((1)/(a^2+b^2) + (1)/(b^2+c^2) + (1)/(c^2+a^2)) := by
  have g := nonneg16 a b c ha hb hc
  unfold gap16 at g
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]

def gap21 (a b c : ℝ) := (a+b+c)^3+9*a*b*c-4*(a+b+c)*(a*b+b*c+c*a)
private theorem case21_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap21 (x+y+z) (y+z) z := by
  unfold gap21
  ring_nf
  positivity
private theorem case21_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap21 (y+z) (x+y+z) z := by
  unfold gap21
  ring_nf
  positivity
private theorem nonneg21 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap21 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap21 u v w := by
    rcases le_total v u with h | h
    · convert case21_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case21_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap21
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap21
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap21
      ring

def gap26 (a b c : ℝ) := ((a+2*b)*(a+2*c)*(b+2*a) + (b+2*c)*(b+2*a)*(c+2*b) + (c+2*a)*(c+2*b)*(a+2*c)) - 3*((c+2*b) * (a+2*c) * (b+2*a))
private theorem case26_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap26 (x+y+z) (y+z) z := by
  unfold gap26
  ring_nf
  positivity
private theorem case26_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap26 (y+z) (x+y+z) z := by
  unfold gap26
  ring_nf
  positivity
private theorem nonneg26 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap26 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap26 u v w := by
    rcases le_total v u with h | h
    · convert case26_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case26_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap26
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap26
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap26
      ring
-- p.125 | 第9章 第26题
theorem q26 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)  : 3 ≤ ((a+2*b)/(c+2*b) + (b+2*c)/(a+2*c) + (c+2*a)/(b+2*a)) := by
  have g := nonneg26 a b c ha.le hb.le hc.le
  unfold gap26 at g
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [g]

def gap27 (a b c : ℝ) := (a+b+c)*((a^4)*(b^2+b*c+c^2)*(c^2+c*a+a^2) + (b^4)*(c^2+c*a+a^2)*(a^2+a*b+b^2) + (c^4)*(a^2+a*b+b^2)*(b^2+b*c+c^2)) - (a^3 + b^3 + c^3)*((a^2+a*b+b^2) * (b^2+b*c+c^2) * (c^2+c*a+a^2))
private theorem case27_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap27 (x+y+z) (y+z) z := by
  unfold gap27
  ring_nf
  positivity
private theorem case27_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap27 (y+z) (x+y+z) z := by
  unfold gap27
  ring_nf
  positivity
private theorem nonneg27 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap27 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap27 u v w := by
    rcases le_total v u with h | h
    · convert case27_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case27_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap27
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap27
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap27
      ring
-- p.125 | 第9章 第27题
theorem q27 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)  : (a^3 + b^3 + c^3)/((a+b+c)) ≤ ((a^4)/(a^2+a*b+b^2) + (b^4)/(b^2+b*c+c^2) + (c^4)/(c^2+c*a+a^2)) := by
  have g := nonneg27 a b c ha.le hb.le hc.le
  unfold gap27 at g
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]

def gap31 (a b c : ℝ) := (a*b+b*c+c*a)*((a^2 + b^2 + c^2)*((1)*(b^2+c^2)*(c^2+a^2) + (1)*(c^2+a^2)*(a^2+b^2) + (1)*(a^2+b^2)*(b^2+c^2))+8*((a^2+b^2) * (b^2+c^2) * (c^2+a^2)))-6*(a^2 + b^2 + c^2)*((a^2+b^2) * (b^2+c^2) * (c^2+a^2))
private theorem case31_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap31 (x+y+z) (y+z) z := by
  unfold gap31
  have key := show 0 ≤ y*(x+y)*(x^2-x*y-y^2)^2*(x^2+2*x*y+2*y^2) by positivity
  refine key.trans ?_
  rw [← sub_nonneg]
  ring_nf
  positivity
private theorem case31_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap31 (y+z) (x+y+z) z := by
  unfold gap31
  have key := show 0 ≤ y*(x+y)*(x^2-x*y-y^2)^2*(x^2+2*x*y+2*y^2) by positivity
  refine key.trans ?_
  rw [← sub_nonneg]
  ring_nf
  positivity
private theorem nonneg31 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap31 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap31 u v w := by
    rcases le_total v u with h | h
    · convert case31_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case31_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap31
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap31
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap31
      ring
-- p.128 | 第9章 第31题
theorem q31 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : 0 < a^2+b^2) (hbc : 0 < b^2+c^2) (hca : 0 < c^2+a^2) (hp : 0 < a*b+b*c+c*a)  : 6/(a*b+b*c+c*a) ≤ ((1)/(a^2+b^2) + (1)/(b^2+c^2) + (1)/(c^2+a^2))+8/(a^2+b^2+c^2) := by
  have g := nonneg31 a b c ha hb hc
  unfold gap31 at g
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]

def gap33 (a b c : ℝ) := 4*(a+b+c)^3 - 27*(a*b^2 + b*c^2 + c*a^2)
private theorem case33_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap33 (x+y+z) (y+z) z := by
  unfold gap33
  ring_nf
  positivity
private theorem case33_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap33 (y+z) (x+y+z) z := by
  unfold gap33
  rcases le_total y x with h | h
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
private theorem nonneg33 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap33 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap33 u v w := by
    rcases le_total v u with h | h
    · convert case33_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case33_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap33
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap33
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap33
      ring

def gap36 (a b c : ℝ) := (a+b+c)^3 - 2*((b+c)*(a^2+b*c) + (c+a)*(b^2+c*a) + (a+b)*(c^2+a*b))
private theorem case36_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap36 (x+y+z) (y+z) z := by
  unfold gap36
  ring_nf
  positivity
private theorem case36_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap36 (y+z) (x+y+z) z := by
  unfold gap36
  ring_nf
  positivity
private theorem nonneg36 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap36 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap36 u v w := by
    rcases le_total v u with h | h
    · convert case36_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case36_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap36
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap36
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap36
      ring

private theorem gmC {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hp : ∏ i, a i = 1) :
    (n : ℝ) ≤ ∑ i, a i := by
  have s := Finset.sum_le_sum (s:=univ) (fun i _ => Real.log_le_sub_one_of_pos (ha i))
  rw [← Real.log_prod univ a (fun i _ => (ha i).ne'), hp, Real.log_one, Finset.sum_sub_distrib] at s
  simp at s
  linarith

-- p.111 | 第9章 第4题
theorem q4 {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hp : ∏ i, a i = 1) :
    ∑ i, 2/(1+a i) ≤ ∑ i, a i := by
  have aux (x : ℝ) (hx : 0 < x) : 2/(1+x) ≤ x/2+5/2-2*√x := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg (x+1-2*√x), Real.sq_sqrt hx.le]
  have g := gmC (fun i => √(a i)) (fun i => Real.sqrt_pos.2 (ha i)) (by
    have h : (∏ i, √(a i))^2 = 1 := by
      rw [← prod_pow,prod_congr rfl (fun i _ => Real.sq_sqrt (ha i).le),hp]
    have u : 0 ≤ ∏ i, √(a i) := prod_nonneg fun i _ => Real.sqrt_nonneg _
    dsimp
    nlinarith)
  have s := Finset.sum_le_sum (s:=univ) (fun i _ => aux _ (ha i))
  rw [sum_sub_distrib,sum_add_distrib,← sum_div,← mul_sum] at s
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  linarith only [s,g,gmC a ha hp]

-- p.113 | 第9章 第8题
theorem q8 {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hp : ∏ i, a i = 1) :
    ∑ i, √(1+(a i)^2) ≤ √2 * ∑ i, a i := by
  have aux (x : ℝ) (hx : 0 < x) : √(1+x^2) ≤ √2 * (x+1-√x) := by
    have r := Real.sq_sqrt hx.le
    have m : 0 ≤ x+1-√x := by nlinarith [sq_nonneg (√x-1)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num)]
    linarith only [sq_nonneg (x+1-2*√x),r]
  have g := gmC (fun i => √(a i)) (fun i => Real.sqrt_pos.2 (ha i)) (by
    have h : (∏ i, √(a i))^2 = 1 := by
      rw [← prod_pow,prod_congr rfl (fun i _ => Real.sq_sqrt (ha i).le),hp]
    have u : 0 ≤ ∏ i, √(a i) := prod_nonneg fun i _ => Real.sqrt_nonneg _
    dsimp
    nlinarith)
  refine (Finset.sum_le_sum (s:=univ) (fun i _ => aux _ (ha i))).trans ?_
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

-- p.123 | 第9章 第22题
theorem q22 {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (f : Equiv.Perm (Fin n)) :
    (√2)^n * ∏ i, (a i+a (f i)) ≤ ∏ i, (a i+a (f i)+a (f (f i))) := by
  apply le_of_sq_le_sq _ (prod_nonneg fun i _ => by have := ha i; have := ha (f i); have := ha (f (f i)); positivity)
  rw [mul_pow, pow_right_comm,Real.sq_sqrt (by norm_num),← prod_pow,← prod_pow]
  have two : (2:ℝ)^n = ∏ _i : Fin n, (2:ℝ) := by simp
  rw [two,← prod_mul_distrib]
  have aux (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      2*(x+y)^2 ≤ (2*x+y)*(x+2*y) := by linarith only [mul_nonneg hx hy]
  refine (prod_le_prod (fun i _ => by positivity) (fun i _ => aux _ _ (ha i) (ha (f i)))).trans ?_
  rw [prod_mul_distrib, ← Equiv.prod_comp f (fun i => a i+2*a (f i)),← prod_mul_distrib]
  apply prod_le_prod
  · intro i _
    have := ha i
    have := ha (f i)
    have := ha (f (f i))
    positivity
  · intro i _
    linarith only [sq_nonneg (a i-a (f (f i)))]

private theorem tangent (x d t : ℝ) (hx : 0 ≤ x) (hd : 0 < d) (ht : 0 < t) :
    x*(3*t^2-d) ≤ 2*t^3*(x/√d) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have e := Real.sq_sqrt hd.le
  linarith only [mul_nonneg hx (mul_nonneg (sq_nonneg (√d-t)) (show 0 ≤ √d+2*t by positivity)),
    congrArg (fun z => x*√d*z) e]

-- p.113 | 第9章 第7题
theorem q7 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+b+c=3) :
    √3 ≤ √(a/(1+2*b*c))+√(b/(1+2*c*a))+√(c/(1+2*a*b)) := by
  have aux (x d : ℝ) (hx : 0 ≤ x) (hd : 0 < d) : 9*x-x^2*d ≤ 6*√3*√(x/d) := by
    let r := √(x/d)
    have hr : 0 ≤ r := by unfold r; positivity
    have u : r^2*d=x := by unfold r; rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hd.ne']
    have v : (√3)^2=3 := Real.sq_sqrt (by norm_num)
    have f := mul_nonneg hr (mul_nonneg (sq_nonneg (r*d-√3)) (show 0 ≤ r*d+2*√3 by positivity))
    change _ ≤ 6*√3*r
    rw [← u]
    linarith only [f,congrArg (fun z => z*r^2*d) v,congrArg (fun z => z*r*√3) v]
  have key : a^2+b^2+c^2+6*a*b*c ≤ 9 := by
    linarith only [congrArg (fun z : ℝ => z^3) h,congrArg (fun z => z*(a^2+b^2+c^2)) h,
      mul_nonneg ha (sq_nonneg (b-c)),mul_nonneg hb (sq_nonneg (c-a)),mul_nonneg hc (sq_nonneg (a-b))]
  apply le_of_mul_le_mul_left _ (show 0 < 6*√3 by positivity)
  linarith only [h,key,congrArg (fun z => z*a*b*c) h,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),
    aux a (1+2*b*c) ha (by positivity),aux b (1+2*c*a) hb (by positivity),aux c (1+2*a*b) hc (by positivity)]

-- p.127 | 第9章 第30题
theorem q30 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (u : 0 < b+c) (v : 0 < c+d) (w : 0 < d+a) (t : 0 < a+b) :
    9 ≤ (1+2*a/(b+c))*(1+2*b/(c+d))*(1+2*c/(d+a))*(1+2*d/(a+b)) := by
  have aux (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z) :
      (1+2*x/(y+z))^2 ≤ (1+x/y)*(1+x/z) := by
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (show 0 ≤ x*(x+y+z) by positivity) (sq_nonneg (y-z))]
  let s := a+b+c+d
  have hs : 0 < s := by unfold s; linarith
  have i := aux (a+c) (a+b) (c+d) (by positivity) t v
  have j := aux (b+d) (b+c) (d+a) (by positivity) u w
  rw [show a+b+(c+d)=s by unfold s; ring] at i
  rw [show b+c+(d+a)=s by unfold s; ring] at j
  have m : 3 ≤ (1+2*(a+c)/s)*(1+2*(b+d)/s) := by
    field_simp
    rw [le_div_iff₀ (by positivity)]
    unfold s
    linarith only [show 0 ≤ (a+c)*(b+d) by positivity]
  have e := mul_le_mul i j (sq_nonneg _) (by positivity)
  rw [← mul_pow] at e
  refine (show (9:ℝ) ≤ _ from (show (9:ℝ) ≤ ((1+2*(a+c)/s)*(1+2*(b+d)/s))^2 by nlinarith).trans e).trans ?_
  apply le_of_eq
  field_simp
  ring

-- p.133 | 第9章 第37题
theorem q37 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a^2+b^2+c^2+a*b*c=4) : a*b*c ≤ a*b+b*c+c*a ∧ a*b+b*c+c*a ≤ 2+a*b*c := by
  have l (x y z : ℝ) (hy : 0 ≤ y) (h : x^2+y^2+z^2+x*y*z=4) : x*z+y ≤ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < y+2 by positivity)
    linarith only [h,sq_nonneg (x-z)]
  have u := l a b c hb h
  have v := l b c a hc (by linarith)
  have w := l c a b ha (by linarith)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (show a ≤ 2 by nlinarith) (mul_nonneg hb hc),
      mul_le_mul_of_nonneg_left (show b ≤ 2 by nlinarith) (mul_nonneg hc ha),
      mul_le_mul_of_nonneg_left (show c ≤ 2 by nlinarith) (mul_nonneg ha hb),show 0 ≤ a*b*c by positivity]
  · rcases le_total 1 a with i | i <;> rcases le_total 1 b with j | j <;> rcases le_total 1 c with k | k
    all_goals first
      | linarith only [u,mul_nonneg hb (show 0 ≤ (a-1)*(c-1) by nlinarith)]
      | linarith only [v,mul_nonneg hc (show 0 ≤ (a-1)*(b-1) by nlinarith)]
      | linarith only [w,mul_nonneg ha (show 0 ≤ (b-1)*(c-1) by nlinarith)]

-- p.122 | 第9章 第21题
theorem q21 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a*b+b*c+c*a=1) (i : 0 < a+b) (j : 0 < b+c) (k : 0 < c+a) :
    5/2 ≤ 1/(a+b)+1/(b+c)+1/(c+a) := by
  have g := nonneg21 a b c ha hb hc
  unfold gap21 at g
  rw [h] at g
  have u : 0 ≤ (a+b+c-2)*(2*(a+b+c)-1)+5*a*b*c := by
    rcases le_total (a+b+c) 2 with l | l
    · linarith only [g,mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 5*(a+b+c)^2-8*(a+b+c)+9 by
        linarith only [sq_nonneg (5*(a+b+c)-4)])]
    · exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h,u,congrArg (fun x => (a+b+c)*x) h]

-- p.130 | 第9章 第33题
theorem q33 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+b+c=3) :
    a*√(1+b^3)+b*√(1+c^3)+c*√(1+a^3) ≤ 5 := by
  have aux (x : ℝ) (hx : 0 ≤ x) : √(1+x^3) ≤ (2+x^2)/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    linarith only [sq_nonneg (x*(x-2))]
  have g := nonneg33 a b c ha hb hc
  unfold gap33 at g
  rw [h] at g
  linarith only [h,g,mul_le_mul_of_nonneg_left (aux b hb) ha,
    mul_le_mul_of_nonneg_left (aux c hc) hb,mul_le_mul_of_nonneg_left (aux a ha) hc]

-- p.132 | 第9章 第36题
theorem q36 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (i : 0 < a^2+b*c) (j : 0 < b^2+c*a) (k : 0 < c^2+a*b) (s : 0 < a+b+c) :
    4 ≤ (b+c)/√(a^2+b*c)+(c+a)/√(b^2+c*a)+(a+b)/√(c^2+a*b) := by
  have g := nonneg36 a b c ha hb hc
  unfold gap36 at g
  let t := (a+b+c)/2
  have ht : 0 < t := by unfold t; positivity
  apply le_of_mul_le_mul_left _ (show 0 < 2*t^3 by positivity)
  have u := tangent (b+c) _ t (by positivity) i ht
  have v := tangent (c+a) _ t (by positivity) j ht
  have w := tangent (a+b) _ t (by positivity) k ht
  unfold t at *
  linarith only [g,u,v,w]

-- p.135 | 第9章 第41题
theorem q41 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a+b+c+a*b*c=4) :
    (a+b+c)/√2 ≤ a/√(b+c)+b/√(c+a)+c/√(a+b) := by
  have g := nonneg21 a b c ha.le hb.le hc.le
  unfold gap21 at g
  have m : a*b+b*c+c*a ≤ a+b+c := by
    rcases le_total (a+b+c) 3 with l | l
    · linarith only [mul_nonneg (show 0 ≤ a+b+c by positivity) (sub_nonneg.mpr l),
        sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
    · apply le_of_mul_le_mul_left _ (show 0 < a+b+c by positivity)
      linarith only [g,h,mul_nonneg (mul_nonneg (show 0 ≤ 4-(a+b+c) by linarith [show 0 < a*b*c by positivity])
        (sub_nonneg.mpr l)) (show 0 ≤ a+b+c+3 by positivity)]
  have ht : 0 < √2 := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < 2*(√2)^3 by positivity)
  have u := tangent a (b+c) _ ha.le (by positivity) ht
  have v := tangent b (c+a) _ hb.le (by positivity) ht
  have w := tangent c (a+b) _ hc.le (by positivity) ht
  rw [show 2*(√2)^3*((a+b+c)/√2) = 2*(√2)^2*(a+b+c) by rw [← mul_div_assoc,div_eq_iff ht.ne']; ring]
  have t : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  rw [t] at u v w ⊢
  linarith only [m,u,v,w]

private theorem pairC (x y z : ℝ) : 0 ≤ x*y ∨ 0 ≤ y*z ∨ 0 ≤ z*x := by
  rcases le_total 0 x with i | i <;> rcases le_total 0 y with j | j <;> rcases le_total 0 z with k | k
  all_goals first | exact Or.inl (mul_nonneg i j) | exact Or.inr (Or.inl (mul_nonneg j k))
                  | exact Or.inr (Or.inr (mul_nonneg k i)) | exact Or.inl (mul_nonneg_of_nonpos_of_nonpos i j)
                  | exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos j k))
                  | exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos k i))

-- p.115 | 第9章 第11题
theorem q11 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a+b+c+d=4) : 4*(a-1)*(b-1)*(c-1)*(d-1) ≤ a^2+b^2+c^2+d^2-4 := by
  have aux (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
      (s : x+y+z+d=4) (p : 0 ≤ (x-1)*(y-1)) :
      4*(x-1)*(y-1)*(z-1)*(d-1) ≤ x^2+y^2+z^2+d^2-4 := by
    have m : (z-1)*(d-1) ≤ 1 := by
      linarith only [mul_nonneg (show 0 ≤ z+d by positivity) (show 0 ≤ 4-z-d by linarith),sq_nonneg (z-d)]
    linarith only [mul_le_mul_of_nonneg_left m p,sq_nonneg (x-y),sq_nonneg (z-d),s,
      congrArg (fun u => u*(x+y-z-d)) s]
  rcases pairC (a-1) (b-1) (c-1) with u|u|u
  · exact aux a b c ha hb hc h u
  · linarith only [aux b c a hb hc ha (by linarith) u]
  · linarith only [aux c a b hc ha hb (by linarith) u]

-- p.119 | 第9章 第17题
theorem q17 (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a*b*c*d=1) : (a+b+c+d)^2 ≤ (1+a^2)*(1+b^2)*(1+c^2)*(1+d^2) := by
  have aux (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (s : x*y*z*d=1)
      (p : 0 ≤ (x-1)*(y-1)) :
      (x+y+z+d)^2 ≤ (1+x^2)*(1+y^2)*(1+z^2)*(1+d^2) := by
    have m : x+y+z+d ≤ d+z+x*y+z*x*d*y := by linarith
    refine (pow_le_pow_left₀ (by positivity) m 2).trans ?_
    linarith only [sq_nonneg (1-z*d),sq_nonneg (y-x*d),sq_nonneg (d*y-z*x*d),
      sq_nonneg (z*y-x),sq_nonneg (z*d*y-z*x),sq_nonneg (x*d*y-z*x*y)]
  rcases pairC (a-1) (b-1) (c-1) with u|u|u
  · exact aux a b c ha hb hc h u
  · linarith only [aux b c a hb hc ha (by linarith) u]
  · linarith only [aux c a b hc ha hb (by linarith) u]

-- p.116 | 第9章 第14题
theorem q14 {n : ℕ} (a : Fin n → ℝ) :
    (n:ℝ)*(∑ i, |a i|) ≤ ∑ i, ∑ j, |a i+a j| := by
  let s (i : Fin n) : ℝ := if a i < 0 then -1 else 1
  let m := ∑ i, s i
  have r : |m| ≤ (n:ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp [s,apply_ite abs]
  have u (i j : Fin n) :
      (n:ℝ)*(|a i|+|a j|+s i*a j+s j*a i) - m*(a i+a j-s i*|a j|-s j*|a i|) ≤
      2*n*|a i+a j| := by
    have k := abs_le.mp r
    have f := mul_le_mul_of_nonneg_left (le_abs_self (a i+a j)) (show (0:ℝ) ≤ n by positivity)
    have g := mul_le_mul_of_nonneg_left (neg_le_abs (a i+a j)) (show (0:ℝ) ≤ n by positivity)
    have l : |m*(a i+a j)| ≤ n*|a i+a j| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right r (abs_nonneg _)
    have t := abs_le.mp l
    unfold s
    split_ifs with x y y
    · rw [abs_of_neg x, abs_of_neg y]; linarith only [g]
    · rw [abs_of_neg x, abs_of_nonneg (le_of_not_gt y)]; linarith only [t.1]
    · rw [abs_of_nonneg (le_of_not_gt x), abs_of_neg y]; linarith only [t.1]
    · rw [abs_of_nonneg (le_of_not_gt x),abs_of_nonneg (le_of_not_gt y)]; linarith only [f]
  have v := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => u i j))
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin] at v
  by_cases hn : n=0
  · subst n; simp
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  unfold m at v
  linarith only [v,mul_nonneg (sq_nonneg m) (show 0 ≤ ∑ i, |a i| from sum_nonneg fun i _ => abs_nonneg _)]

private theorem maxC (x y z : ℝ) : (y ≤ x ∧ z ≤ x) ∨ (z ≤ y ∧ x ≤ y) ∨ (x ≤ z ∧ y ≤ z) := by
  rcases le_total y x with i|i
  · rcases le_total z x with j|j
    · exact Or.inl ⟨i,j⟩
    exact Or.inr (Or.inr ⟨j,i.trans j⟩)
  rcases le_total z y with j|j
  · exact Or.inr (Or.inl ⟨j,i⟩)
  exact Or.inr (Or.inr ⟨i.trans j,j⟩)

-- p.117 | 第9章 第15题
theorem q15 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    2*(√(a^2+b*c)+√(b^2+c*a)+√(c^2+a*b)) ≤ 3*(a+b+c) := by
  have aux (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (m : y ≤ x ∧ z ≤ x) :
      2*(√(x^2+y*z)+√(y^2+z*x)+√(z^2+x*y)) ≤ 3*(x+y+z) := by
    have r := Real.sq_sqrt (show 0 ≤ x^2+y*z by positivity)
    have u := Real.sq_sqrt (show 0 ≤ y^2+z*x by positivity)
    have v := Real.sq_sqrt (show 0 ≤ z^2+x*y by positivity)
    have f : 0 ≤ √(x^2+y*z)-x := by nlinarith [Real.sqrt_nonneg (x^2+y*z),mul_nonneg hy hz]
    have g : 2*x*(√(x^2+y*z)-x) ≤ y*z := by linarith only [r,sq_nonneg (√(x^2+y*z)-x)]
    have p := mul_nonneg (show 0 ≤ 2*x-y-z by linarith [m.1,m.2]) f
    have bnd : 2*(√(y^2+z*x)+√(z^2+x*y)) ≤ 3*(x+y+z)-2*√(x^2+y*z) := by
      apply le_of_sq_le_sq
      · linarith only [r,u,v,p,g,sq_nonneg (x-y-z),mul_nonneg hy hz,sq_nonneg (√(y^2+z*x)-√(z^2+x*y))]
      · have t : √(x^2+y*z) ≤ x+y+z := by
          apply le_of_sq_le_sq _ (by positivity)
          linarith only [r,sq_nonneg y,sq_nonneg z,mul_nonneg hy hz,mul_nonneg hx hy,mul_nonneg hx hz]
        linarith
    linarith only [bnd]
  rcases maxC a b c with h|h|h
  · exact aux a b c ha hb hc h
  · linarith only [aux b c a hb hc ha h]
  · linarith only [aux c a b hc ha hb h]

-- p.123 | 第9章 第23题
theorem q23 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+b+c=3)
    (p : 0 < a^3*b^3+b^3*c^3+c^3*a^3) :
    (a^3+b^3+c^3)/36 ≤ (a*b+b*c+c*a)/(a^3*b^3+b^3*c^3+c^3*a^3) := by
  rw [div_le_div_iff₀ (by positivity) p]
  have aux (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (s : x+y+z=3)
      (m : y ≤ x ∧ z ≤ x) :
      (x^3+y^3+z^3)*(x^3*y^3+y^3*z^3+z^3*x^3) ≤ (x*y+y*z+z*x)*36 := by
    have l : x^3+y^3+z^3 ≤ x^3+(y+z)^3 := by linarith only [show 0 ≤ y*z*(y+z) by positivity]
    have u : x^3*y^3+y^3*z^3+z^3*x^3 ≤ x^3*(y+z)^3 := by
      obtain ⟨i,hi,e⟩ := exists_nonneg_add_of_le m.1
      have t := mul_le_mul (pow_le_pow_left₀ hy m.1 2) m.2 hz (sq_nonneg x)
      linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ y*z^2 by positivity),show 0 ≤ x^3*y*z^2 by positivity,
        show 0 ≤ x^3*y^2*z by positivity]
    refine (mul_le_mul l u (by positivity) (by positivity)).trans ?_
    have t : x^3+(y+z)^3=27-9*(x*(y+z)) := by
      linarith only [congrArg (fun w : ℝ => w^3) s,congrArg (fun w => x*(y+z)*w) s]
    rw [t]
    linarith only [mul_nonneg (show 0 ≤ x*(y+z)*(x*(y+z)+1) by positivity) (sq_nonneg (x*(y+z)-2)),
      mul_nonneg hy hz]
  rcases maxC a b c with m|m|m
  · exact aux a b c ha hb hc h m
  · linarith only [aux b c a hb hc ha (by linarith) m]
  · linarith only [aux c a b hc ha hb (by linarith) m]

-- p.120 | 第9章 第18题
theorem q18 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a+b+c=1) :
    a*b/√(a*b+b*c)+b*c/√(b*c+c*a)+c*a/√(c*a+a*b) ≤ 1/√2 := by
  have aux (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
      √2*(x*y/√(x*y+y*z)) ≤ (x+y)/4+2*x^2*y/((x+y)*(x+z)) := by
    have eq : (√2*(x*y/√(x*y+y*z)))^2*(x+z) = 2*x^2*y := by
      rw [mul_pow,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      field_simp
      ring
    have key := mul_nonneg (show 0 ≤ x+z by positivity) (sq_nonneg (√2*(x*y/√(x*y+y*z))-(x+y)/2))
    have t : (√2*(x*y/√(x*y+y*z))-(x+y)/4)*((x+y)*(x+z)) ≤ 2*x^2*y := by linarith only [eq,key]
    linarith only [(le_div_iff₀ (show 0 < (x+y)*(x+z) by positivity)).mpr t]
  have s : 2*a^2*b/((a+b)*(a+c))+2*b^2*c/((b+c)*(b+a))+2*c^2*a/((c+a)*(c+b)) ≤ (a+b+c)/2 := by
    rw [add_comm b a, add_comm c b,add_comm c a]
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have t : 0 ≤ (a+b)*(b+c)*(a+c) := by positivity
    linarith only [mul_nonneg t (mul_nonneg (show 0 ≤ a*b by positivity) (sq_nonneg (a-b))),
      mul_nonneg t (mul_nonneg (show 0 ≤ b*c by positivity) (sq_nonneg (b-c))),mul_nonneg t (mul_nonneg (show 0 ≤ c*a by positivity) (sq_nonneg (c-a)))]
  rw [le_div_iff₀ (by positivity)]
  linarith only [h,s,aux a b c ha hb hc,aux b c a hb hc ha,aux c a b hc ha hb]

def gap10 (a b c : ℝ) := 2*((b^2)*((b+c)*(b+2*c))*((c+a)*(c+2*a)) + (c^2)*((c+a)*(c+2*a))*((a+b)*(a+2*b)) + (a^2)*((a+b)*(a+2*b))*((b+c)*(b+2*c))) - (((a+b)*(a+2*b)) * ((b+c)*(b+2*c)) * ((c+a)*(c+2*a)))
private theorem case10_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap10 (x+y+z) (y+z) z := by
  unfold gap10
  refine (sq_nonneg (2*x^2*z-x*y^2)).trans ?_
  rw [← sub_nonneg]
  ring_nf
  positivity
private theorem case10_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap10 (y+z) (x+y+z) z := by
  unfold gap10
  ring_nf
  positivity
private theorem nonneg10 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap10 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap10 u v w := by
    rcases le_total v u with h | h
    · convert case10_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case10_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap10
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap10
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap10
      ring

-- p.115 | 第9章 第10题
theorem q10 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c) (h : a*b*c=1) :
    1/2 ≤ 1/((a+1)*(a+2))+1/((b+1)*(b+2))+1/((c+1)*(c+2)) := by
  have aux (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
      1/2 ≤ 1/((x/y+1)*(x/y+2))+1/((y/z+1)*(y/z+2))+1/((z/x+1)*(z/x+2)) := by
    have g := nonneg10 x y z hx.le hy.le hz.le
    unfold gap10 at g
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [g]
  have e := aux (a*b) b 1 (by positivity) hb (by norm_num)
  rw [mul_div_cancel_right₀ _ hb.ne',div_one,show 1/(a*b)=c by rw [div_eq_iff (by positivity)]; linarith] at e
  exact e
def gap9 (k : ℝ) (a b c : ℝ) := (a^2*c + b^2*a + c^2*b)*((a+k*c) * (b+k*a) * (c+k*b)) - a*b*c*((a+k*b)*(b+k*a)*(c+k*b) + (b+k*c)*(c+k*b)*(a+k*c) + (c+k*a)*(a+k*c)*(b+k*a))
private theorem case9_0 (k : ℝ) (hk : 0 < k) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap9 k (x+y+z) (y+z) z := by
  unfold gap9
  ring_nf
  positivity
private theorem case9_1 (k : ℝ) (hk : 0 < k) (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap9 k (y+z) (x+y+z) z := by
  unfold gap9
  ring_nf
  positivity
private theorem nonneg9 (k : ℝ) (hk : 0 < k) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap9 k a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap9 k u v w := by
    rcases le_total v u with h | h
    · convert case9_0 k hk (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case9_1 k hk (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap9
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap9
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap9
      ring

-- p.114 | 第9章 第9题
theorem q9 (a b c k : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hk : 0 < k) :
    (a+k*b)/(a+k*c)+(b+k*c)/(b+k*a)+(c+k*a)/(c+k*b) ≤ a/b+b/c+c/a := by
  have g := nonneg9 k hk a b c ha.le hb.le hc.le
  unfold gap9 at g
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]
def gap5 (a b c : ℝ) := let x := a; let y := b; let z := c; ((y+z)+(z+x)+(x+y))*((y+z)*(z+x)+(z+x)*(x+y)+(x+y)*(y+z))*(((z+x)+(x+y)) * ((x+y)+(y+z)) * ((y+z)+(z+x))) - 6*(y+z)*(z+x)*(x+y)*(((y+z))*((x+y)+(y+z))*((y+z)+(z+x)) + ((z+x))*((y+z)+(z+x))*((z+x)+(x+y)) + ((x+y))*((z+x)+(x+y))*((x+y)+(y+z)))
private theorem case5_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap5 (x+y+z) (y+z) z := by
  unfold gap5
  ring_nf
  positivity
private theorem case5_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap5 (y+z) (x+y+z) z := by
  unfold gap5
  ring_nf
  positivity
private theorem nonneg5 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap5 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap5 u v w := by
    rcases le_total v u with h | h
    · convert case5_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case5_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap5
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap5
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap5
      ring

-- p.112 | 第9章 第5题
theorem q5 (a b c : ℝ) (ha : 1 ≤ a ∧ a ≤ 2) (hb : 1 ≤ b ∧ b ≤ 2) (hc : 1 ≤ c ∧ c ≤ 2) :
    6*(a/(b+c)+b/(c+a)+c/(a+b)) ≤ (a+b+c)*(1/a+1/b+1/c) := by
  have h := nonneg5 (b+c-a) (c+a-b) (a+b-c) (by linarith [ha.2,hb.1,hc.1])
    (by linarith [ha.1,hb.2,hc.1]) (by linarith [ha.1,hb.1,hc.2])
  unfold gap5 at h; dsimp only at h
  have u : 0 < a := by linarith [ha.1]
  have v : 0 < b := by linarith [hb.1]
  have w : 0 < c := by linarith [hc.1]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

-- p.121 | 第9章 第20题
theorem q20 (a b c : ℝ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1)
    (h : a+b+c=0) : 3 ≤ √(1+a+b^2)+√(1+b+c^2)+√(1+c+a^2) := by
  have aux (x y z : ℝ) (hx : -1 ≤ x) (hy : -1 ≤ y) (hz : -1 ≤ z ∧ z ≤ 1)
      (s : x+y+z=0) (p : 0 ≤ (x+y^2)*(y+z^2)) :
      3 ≤ √(1+x+y^2)+√(1+y+z^2)+√(1+z+x^2) := by
    have l := Real.sq_sqrt (show 0 ≤ 1+x+y^2 by nlinarith)
    have m := Real.sq_sqrt (show 0 ≤ 1+y+z^2 by nlinarith)
    have n := Real.sq_sqrt (show 0 ≤ 1+z+x^2 by nlinarith [hz.1])
    have r := Real.sq_sqrt (show 0 ≤ 1-z+z^2+y^2 by nlinarith [hz.2])
    have t := Real.sq_sqrt (show 0 ≤ 1-z+z^2 by nlinarith [hz.2])
    have u := Real.sq_sqrt (show 0 ≤ 1+z by linarith [hz.1])
    have j : 1+√(1-z+z^2+y^2) ≤ √(1+x+y^2)+√(1+y+z^2) := by
      have k : √(1-z+z^2+y^2) ≤ √(1+x+y^2)*√(1+y+z^2) := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,l,m,r]
        linarith only [p,s]
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [l,m,r,k,s]
    have v : 1-z^2 ≤ √(1-z+z^2)*√(1+z) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,t,u]
      linarith only [mul_nonneg (sq_nonneg z) (mul_nonneg (show 0 ≤ 2-z by linarith [hz.2])
        (show 0 ≤ z+1 by linarith [hz.1]))]
    have w : √(1-z+z^2)*√(1+z)+x*y ≤ √(1-z+z^2+y^2)*√(1+z+x^2) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,r,n,add_sq,mul_pow,t,u]
      have q := sq_nonneg (x*√(1-z+z^2)-y*√(1+z))
      rw [sub_sq,mul_pow,mul_pow,t,u] at q
      linarith only [q]
    have f : 2 ≤ √(1-z+z^2+y^2)+√(1+z+x^2) := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [r,n,v,w,congrArg (fun t : ℝ => t^2) (show x+y = -z by linarith)]
    linarith only [f,j]
  rcases pairC (a+b^2) (b+c^2) (c+a^2) with p|p|p
  · exact aux a b c ha.1 hb.1 hc h p
  · linarith only [aux b c a hb.1 hc.1 ha (by linarith) p]
  · linarith only [aux c a b hc.1 ha.1 hb (by linarith) p]

-- p.131 | 第9章 第35题
theorem q35 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (i : 0 < a^3+b*c) (j : 0 < b^3+c*a) (k : 0 < c^3+a*b) (h : a^2+b^2+c^2=1) :
    3 ≤ a/(a^3+b*c)+b/(b^3+c*a)+c/(c^3+a*b) := by
  have aux (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
      (l : 0 < x^3+y*z) (m : 0 < y^3+z*x) (n : 0 < z^3+x*y) (s : x^2+y^2+z^2=1)
      (p : x/(x^3+y*z) < 1) :
      3 ≤ x/(x^3+y*z)+y/(y^3+z*x)+z/(z^3+x*y) := by
    have u := (div_lt_iff₀ l).mp p
    have yz : 0 < y*z := by linarith only [u,congrArg (fun w => x*w) s,show 0 ≤ x*(y^2+z^2) by positivity]
    have hy' : 0 < y := lt_of_le_of_ne hy (by intro e; rw [← e] at yz; simp at yz)
    have hz' : 0 < z := lt_of_le_of_ne hz (by intro e; rw [← e] at yz; simp at yz)
    have v : 2-(y^3+z*x)/y ≤ y/(y^3+z*x) := by
      field_simp
      rw [div_le_div_iff₀ (by positivity) m]
      linarith only [sq_nonneg (y^3+z*x-y)]
    have w : 2-(z^3+x*y)/z ≤ z/(z^3+x*y) := by
      field_simp
      rw [div_le_div_iff₀ (by positivity) n]
      linarith only [sq_nonneg (z^3+x*y-z)]
    have t : (y^3+z*x)/y+(z^3+x*y)/z ≤ 1+x/(x^3+y*z) := by
      field_simp
      rw [div_le_div_iff₀ (by positivity) l]
      linarith only [congrArg (fun r => r*((x^3+y*z)*(y*z+x))) s,
        mul_le_mul_of_nonneg_left u.le (show 0 ≤ x^3 by positivity),show 0 ≤ x^5*y*z by positivity,show 0 ≤ x^2*y^2*z^2 by positivity]
    linarith only [v,w,t]
  rcases lt_or_ge (a/(a^3+b*c)) 1 with p|p
  · exact aux a b c ha hb hc i j k h p
  rcases lt_or_ge (b/(b^3+c*a)) 1 with q|q
  · linarith only [aux b c a hb hc ha j k i (by linarith) q]
  rcases lt_or_ge (c/(c^3+a*b)) 1 with r|r
  · linarith only [aux c a b hc ha hb k i j (by linarith) r]
  linarith

noncomputable def rhs39 (a b c : ℝ) :=
    1/|a^2-b^2|+1/|b^2-c^2|+1/|c^2-a^2|+8/(a^2+b^2+c^2)
-- p.134 | 第9章 第39题
theorem q39 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (i : a ≠ b) (j : b ≠ c) (k : c ≠ a) :
    28/(a+b+c)^2 ≤ rhs39 a b c := by
  have aux (x y z : ℝ) (hz : 0 < z) (u : y < x) (v : z < y) :
      28/(x+y+z)^2 ≤ rhs39 x y z := by
    have hy := hz.trans v
    have hx := hy.trans u
    have l : 0 < x^2-y^2 := by nlinarith
    have m : 0 < y^2-z^2 := by nlinarith
    have n : 0 < x^2-z^2 := by linarith
    unfold rhs39
    rw [abs_of_pos l, abs_of_pos m,abs_sub_comm (z^2),abs_of_pos n]
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    obtain ⟨d,hd,e⟩ := exists_nonneg_add_of_le u.le
    obtain ⟨f,hf,g⟩ := exists_nonneg_add_of_le v.le
    rw [← e,← g,← sub_nonneg]
    rcases le_total d f with t|t
    · obtain ⟨r,hr,w⟩ := exists_nonneg_add_of_le t
      rw [← w]
      ring_nf
      positivity
    · obtain ⟨r,hr,w⟩ := exists_nonneg_add_of_le t
      rw [← w]
      ring_nf
      positivity
  have rot (x y z : ℝ) : 28/(x+y+z)^2 ≤ rhs39 y z x → 28/(x+y+z)^2 ≤ rhs39 x y z := by
    unfold rhs39
    rw [show y^2+z^2+x^2=x^2+y^2+z^2 by ring]; intro h; linarith
  have cyc (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (u : z < x) (v : z < y) (w : x ≠ y) :
      28/(x+y+z)^2 ≤ rhs39 x y z := by
    rcases lt_or_gt_of_ne w with l|l
    · have t := aux y x z hz l u
      unfold rhs39 at *
      rw [abs_sub_comm (y^2) (x^2),abs_sub_comm (x^2) (z^2),abs_sub_comm (z^2) (y^2),
        show y^2+x^2+z^2=x^2+y^2+z^2 by ring,show y+x+z=x+y+z by ring] at t
      linarith only [t]
    exact aux x y z hz l v
  rcases lt_or_gt_of_ne k with l|l
  · rcases lt_or_gt_of_ne j with m|m
    · apply rot
      rw [show a+b+c=b+c+a by ring]
      apply rot
      rw [show b+c+a=c+a+b by ring]
      exact cyc c a b hc ha hb m (m.trans l) k
    exact cyc a b c ha hb hc l m i
  rcases lt_or_gt_of_ne i with m|m
  · apply rot
    rw [show a+b+c=b+c+a by ring]
    exact cyc b c a hb hc ha m l j
  apply rot
  rw [show a+b+c=b+c+a by ring]
  apply rot
  rw [show b+c+a=c+a+b by ring]
  exact cyc c a b hc ha hb (m.trans l) m k

private theorem mid40 (x y z : ℝ) :
    0 ≤ (x-y)*(y-z) ∨ 0 ≤ (y-z)*(z-x) ∨ 0 ≤ (z-x)*(x-y) := by
  rcases le_total x y with i|i <;> rcases le_total y z with j|j <;> rcases le_total z x with k|k
  all_goals first | exact Or.inl (mul_nonneg (sub_nonneg.mpr i) (sub_nonneg.mpr j))
                  | exact Or.inr (Or.inl (mul_nonneg (sub_nonneg.mpr j) (sub_nonneg.mpr k)))
                  | exact Or.inr (Or.inr (mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr i)))
                  | exact Or.inl (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr i) (sub_nonpos.mpr j))
                  | exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr j) (sub_nonpos.mpr k)))
                  | exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr k) (sub_nonpos.mpr i)))

-- p.134 | 第9章 第40题
theorem q40 (k : ℝ) :
    (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      8+k ≤ (a+b)*(b+c)*(c+a)/(a*b*c)+k*(a*b+b*c+c*a)/(a^2+b^2+c^2)) ↔ k ≤ 4*√2 := by
  have r : (√2)^2=2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    have t := h (√2) 1 1 (by positivity) (by norm_num) (by norm_num)
    rw [r] at t
    field_simp at t
    rw [le_div_iff₀ (by positivity)] at t
    apply le_of_mul_le_mul_left _ (show 0 < 3*√2-4 by nlinarith [Real.sqrt_nonneg 2])
    linarith only [r,t,congrArg (fun w => k*w) r]
  intro h a b c ha hb hc
  have pair (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
      0 ≤ (y+z)*(x^2+y^2+z^2)-k*x*y*z := by
    have f : 0 ≤ x^2+y^2+z^2-√2*x*(y+z) := by
      linarith only [sq_nonneg (√2*x-y-z),sq_nonneg (y-z),congrArg (fun w => w*x^2) r]
    linarith only [mul_nonneg (show 0 ≤ y+z by positivity) f,
      mul_nonneg (show 0 ≤ √2*x by positivity) (sq_nonneg (y-z)),
      mul_le_mul_of_nonneg_right h (show 0 ≤ x*y*z by positivity)]
  have aux (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (p : 0 ≤ (x-y)*(y-z)) :
      0 ≤ (x+y)*(y+z)*(z+x)*(x^2+y^2+z^2)+k*(x*y+y*z+z*x)*x*y*z-(8+k)*x*y*z*(x^2+y^2+z^2) := by
    have f : 0 ≤ 2*y*(x^2+y^2+z^2)-k*x*y*z := by
      have f : 0 ≤ 2*(x^2+y^2+z^2)-4*√2*x*z := by
        rcases le_total x y with l|l
        · linarith only [sq_nonneg (2*x-√2*z),congrArg (fun w => w*z^2) r,
            show x^2 ≤ y^2 by nlinarith]
        have t : z ≤ y ∨ x = y := by
          rcases l.eq_or_lt with l|l
          · exact Or.inr l.symm
          left; by_contra m; linarith only [p,mul_pos (sub_pos.mpr l) (sub_pos.mpr (lt_of_not_ge m))]
        rcases t with t|t
        · linarith only [sq_nonneg (2*z-√2*x),congrArg (fun w => w*x^2) r,show z^2 ≤ y^2 by nlinarith]
        · subst x
          linarith only [sq_nonneg (2*y-√2*z),congrArg (fun w => w*z^2) r]
      linarith only [mul_nonneg hy.le f,mul_le_mul_of_nonneg_right h (show 0 ≤ x*y*z by positivity)]
    linarith only [mul_nonneg f p,mul_nonneg (pair x y z hx hy hz) (sq_nonneg (x-y)),
      mul_nonneg (pair z x y hz hx hy) (sq_nonneg (y-z))]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  rcases mid40 a b c with p|p|p
  · linarith only [aux a b c ha hb hc p]
  · linarith only [aux b c a hb hc ha p]
  · linarith only [aux c a b hc ha hb p]

private theorem cmid (x y z : ℝ) :
    (x ≤ y ∧ y ≤ z ∨ z ≤ y ∧ y ≤ x) ∨ (y ≤ z ∧ z ≤ x ∨ x ≤ z ∧ z ≤ y) ∨
    (z ≤ x ∧ x ≤ y ∨ y ≤ x ∧ x ≤ z) := by
  rcases le_total x y with i|i <;> rcases le_total y z with j|j <;> rcases le_total z x with k|k
  all_goals first | exact Or.inl (Or.inl ⟨i,j⟩) | exact Or.inl (Or.inr ⟨j,i⟩)
                  | exact Or.inr (Or.inl (Or.inl ⟨j,k⟩)) | exact Or.inr (Or.inl (Or.inr ⟨k,j⟩))
                  | exact Or.inr (Or.inr (Or.inl ⟨k,i⟩)) | exact Or.inr (Or.inr (Or.inr ⟨i,k⟩))

-- p.129 | 第9章 第32题
theorem q32 (a b c k : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hk : 3/2 ≤ k) :
    1/2*(a^(k-1)+b^(k-1)+c^(k-1)) ≤ a^k/(a+b)+b^k/(b+c)+c^k/(c+a) := by
  let f (x : ℝ) := x^(k-3/2)
  have mono (x y : ℝ) (hx : 0 < x) (h : x ≤ y) : f x ≤ f y :=
    Real.rpow_le_rpow hx.le h (by linarith)
  have aux (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      x^(k-1)-f x*√y/2 ≤ x^k/(x+y) := by
    have e : x^(k-1)=f x*√x := by
      unfold f
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hx]
      congr 1
      ring
    have t : x^k=x^(k-1)*x := by
      rw [← Real.rpow_add_one hx.ne',sub_add_cancel]
    rw [t,e,le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg (show 0 ≤ f x*√y by unfold f; positivity) (sq_nonneg (√x-√y)),
      congrArg (fun w => w*f x*√y) (Real.sq_sqrt hx.le),congrArg (fun w => w*f x*√y) (Real.sq_sqrt hy.le),
      congrArg (fun w => w*f x*√x) (Real.sq_sqrt hy.le)]
  have ordered (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
      (m : x ≤ y ∧ y ≤ z ∨ z ≤ y ∧ y ≤ x) :
      1/2*(x^(k-1)+y^(k-1)+z^(k-1)) ≤ x^k/(x+y)+y^k/(y+z)+z^k/(z+x) := by
    have s : 0 ≤ (f x-f z)*(√x-√y)+(f y-f z)*(√y-√z) := by
      rcases m with ⟨l,r⟩|⟨l,r⟩
      · exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (mono x z hx (l.trans r)))
          (sub_nonpos.mpr (Real.sqrt_le_sqrt l))) (mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (mono y z hy r)) (sub_nonpos.mpr (Real.sqrt_le_sqrt r)))
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr (mono z x hz (l.trans r)))
        (sub_nonneg.mpr (Real.sqrt_le_sqrt r))) (mul_nonneg
          (sub_nonneg.mpr (mono z y hz l)) (sub_nonneg.mpr (Real.sqrt_le_sqrt l)))
    have e (w : ℝ) (hw : 0 < w) : w^(k-1)=f w*√w := by
      unfold f
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hw]
      congr 1
      ring
    linarith only [aux x y hx hy,aux y z hy hz,aux z x hz hx,s,e x hx,e y hy,e z hz]
  rcases cmid a b c with u|u|u
  · exact ordered a b c ha hb hc u
  · linarith only [ordered b c a hb hc ha u]
  · linarith only [ordered c a b hc ha hb u]

-- p.133 | 第9章 第38题
theorem q38 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (i : 0 < b^2+c^2) (j : 0 < c^2+a^2) (k : 0 < a^2+b^2) :
    3 ≤ √((a^2+2*b*c)/(b^2+c^2))+√((b^2+2*c*a)/(c^2+a^2))+√((c^2+2*a*b)/(a^2+b^2)) := by
  have aux (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (u : 0 < y^2+z^2)
      (v : 0 < z^2+x^2) (w : 0 < x^2+y^2) (l : z ≤ x) (m : z ≤ y) :
      3 ≤ √((x^2+2*y*z)/(y^2+z^2))+√((y^2+2*z*x)/(z^2+x^2))+√((z^2+2*x*y)/(x^2+y^2)) := by
    have xp : 0 < x := by nlinarith
    have yp : 0 < y := by nlinarith
    let r := √((z^2+x^2)/(y^2+z^2))
    let s := √((y^2+z^2)/(z^2+x^2))
    let t := √(2*x*y/(x^2+y^2))
    have rs : r*s=1 := by
      unfold r s
      rw [← Real.sqrt_mul (by positivity),div_mul_div_cancel₀ u.ne',div_self v.ne',Real.sqrt_one]
    have h : 2 ≤ r+s := by
      have p : 0 ≤ r+s := by unfold r s; positivity
      nlinarith [sq_nonneg (r-s)]
    have g : (x^2+y^2)/(x*y) ≤ (r+s)^2-2 := by
      rw [add_sq,show 2*r*s=2 by linarith only [rs]]
      unfold r s
      rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      rw [show ∀ x y : ℝ, x+2+y-2=x+y from fun x y => by ring]
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_nonneg (mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ x^2+x*y+y^2+z^2 by positivity))
        (show 0 ≤ x*y-z^2 by nlinarith)]
    have key : 2 ≤ ((r+s)^2-2)*t^2 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right g (sq_nonneg t))
      unfold t
      rw [Real.sq_sqrt (by positivity)]
      apply le_of_eq
      field_simp
      ring
    have bnd : 3 ≤ r+s+t := by
      rcases le_total 3 (r+s) with p|p
      · linarith only [p,show 0 ≤ t by unfold t; positivity]
      have d : 3-(r+s) ≤ t := by
        apply le_of_sq_le_sq _ (by unfold t; positivity)
        apply le_of_mul_le_mul_left _ (show 0 < (r+s)^2-2 by nlinarith)
        linarith only [key,mul_nonneg (sq_nonneg (r+s-2)) (show 0 ≤ -(r+s)^2+2*(r+s)+5 by nlinarith)]
      linarith
    refine bnd.trans (add_le_add (add_le_add ?_ ?_) ?_)
    · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by nlinarith) u.le)
    · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by nlinarith) v.le)
    · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by nlinarith) w.le)
  rcases le_total c a with u|u
  · rcases le_total c b with v|v
    · exact aux a b c ha hb hc i j k u v
    linarith only [aux c a b hc ha hb k i j v (v.trans u)]
  rcases le_total a b with v|v
  · linarith only [aux b c a hb hc ha j k i v u]
  linarith only [aux c a b hc ha hb k i j (v.trans u) v]

private noncomputable def f34 (x y z : ℝ) := √(x*(y+z))
private noncomputable def g34 (_x y z : ℝ) := √(y*z*(y+z))

-- p.130 | 第9章 第34题
theorem q34 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a+b+c=1) :
    a/√(1/b-1)+b/√(1/c-1)+c/√(1/a-1) ≤ 3*√3/4*√((1-a)*(1-b)*(1-c)) := by
  have term (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (s : x+y+z=1) :
      x/√(1/y-1)*√((x+y)*(y+z)*(z+x))=f34 x y z*g34 z x y := by
    have p : 1/y-1=(z+x)/y := by field_simp; linarith
    unfold f34 g34
    rw [p,← Real.sqrt_mul (by positivity),div_mul_eq_mul_div, mul_div_assoc,
      ← Real.sqrt_div (by positivity)]
    rw [show (x+y)*(y+z)*(z+x)/((z+x)/y)=(x+y)*(y+z)*y by field_simp; ring]
    rw [show x*√((x+y)*(y+z)*y) = √(x^2*((x+y)*(y+z)*y)) by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx.le]]
    congr 1
    ring
  have aux (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (s : x+y+z=1)
      (m : x ≤ y ∧ y ≤ z ∨ z ≤ y ∧ y ≤ x) :
      f34 x y z*g34 z x y+f34 y z x*g34 x y z+f34 z x y*g34 y z x ≤
      3*√3/4*((x+y)*(y+z)*(z+x)) := by
    have comp (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (p : u ≤ v) :
        f34 u v w ≤ f34 v w u ∧ g34 v w u ≤ g34 u v w := by
      unfold f34 g34
      constructor
      · exact Real.sqrt_le_sqrt (by nlinarith)
      · exact Real.sqrt_le_sqrt (by linarith only [mul_nonneg (sub_nonneg.mpr p) (show 0 ≤ w*(u+v+w) by positivity)])
    have key : 0 ≤ (f34 z x y-f34 y z x)*(g34 x y z-g34 y z x) := by
      rcases m with ⟨l,r⟩|⟨l,r⟩
      · exact mul_nonneg (sub_nonneg.mpr (comp y z x hy hz hx r).1) (sub_nonneg.mpr (comp x y z hx hy hz l).2)
      · have u := (comp z y x hz hy hx l).1
        have v := (comp y x z hy hx hz r).2
        unfold f34 at u
        unfold g34 at v
        unfold f34 g34
        rw [add_comm y x,add_comm x z] at u
        rw [mul_comm z y,add_comm z y,mul_comm x z,add_comm x z] at v
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr u) (sub_nonpos.mpr v)
    let d := (x+y)*(y+z)
    have e : d=y+x*z := by unfold d; linarith only [congrArg (fun w => y*w) s]
    have t : √(d*y)+√(x*y*z) ≤ 3*√3/4*d := by
      apply le_of_sq_le_sq _ (by unfold d; positivity)
      rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
      have p := sq_nonneg (√(d*y)-2*√(x*y*z))
      have u := Real.sq_sqrt (show 0 ≤ d*y by unfold d; positivity)
      have v := Real.sq_sqrt (show 0 ≤ x*y*z by positivity)
      rw [e] at p u ⊢
      linarith only [p,u,v,sq_nonneg (3*x*z-y)]
    have l : f34 x y z*g34 z x y=x*√(d*y) := by
      unfold f34 g34 d
      rw [← Real.sqrt_mul (by positivity),show x*√((x+y)*(y+z)*y) = √(x^2*((x+y)*(y+z)*y)) by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx.le]]
      congr 1
      ring
    have r : f34 z x y*g34 x y z=z*√(d*y) := by
      unfold f34 g34 d
      rw [← Real.sqrt_mul (by positivity),show z*√((x+y)*(y+z)*y) = √(z^2*((x+y)*(y+z)*y)) by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hz.le]]
      congr 1
      ring
    have q : f34 y z x*g34 y z x=(z+x)*√(x*y*z) := by
      unfold f34 g34
      rw [← Real.sqrt_mul (by positivity),show (z+x)*√(x*y*z) = √((z+x)^2*(x*y*z)) by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]]
      congr 1
      ring
    have w := mul_le_mul_of_nonneg_left t (show 0 ≤ z+x by positivity)
    unfold d at l r w
    linarith only [key,l,r,q,w]
  rw [show (1-a)*(1-b)*(1-c)=(a+b)*(b+c)*(c+a) by
    rw [show 1-a=b+c by linarith,show 1-b=c+a by linarith,show 1-c=a+b by linarith]; ring]
  apply le_of_mul_le_mul_right _ (show 0 < √((a+b)*(b+c)*(c+a)) by positivity)
  rw [add_mul,add_mul,term a b c ha hb hc h,mul_assoc (3*√3/4),← sq,Real.sq_sqrt (by positivity)]
  have u := term b c a hb hc ha (by linarith)
  have v := term c a b hc ha hb (by linarith)
  rw [show (b+c)*(c+a)*(a+b)=(a+b)*(b+c)*(c+a) by ring] at u
  rw [show (c+a)*(a+b)*(b+c)=(a+b)*(b+c)*(c+a) by ring] at v
  rw [u,v]
  rcases cmid a b c with m|m|m
  · exact aux a b c ha hb hc h m
  · linarith only [aux b c a hb hc ha (by linarith) m]
  · linarith only [aux c a b hc ha hb (by linarith) m]

noncomputable def K19 : ℝ := √((71-17*√17)/32)
private noncomputable def W19 : ℝ := (1+√17)/4

private theorem w19facts : 1 < W19 ∧ W19 < 2 ∧ 2*W19^2-W19-2=0 ∧
    (2-W19^2)*(W19-1)^2=(71-17*√17)/32 := by
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  have u : 1 < W19 := by unfold W19; nlinarith [Real.sqrt_nonneg 17]
  have v : W19 < 2 := by unfold W19; nlinarith
  have t : 2*W19^2-W19-2=0 := by unfold W19; linarith only [e]
  refine ⟨u,v,t,?_⟩
  have g : √17=4*W19-1 := by unfold W19; ring
  rw [g]
  linarith only [t,congrArg (fun z => z*W19) t,congrArg (fun z => z*W19^2) t]

private theorem k19eq : K19^2=(2-W19^2)*(W19-1)^2 := by
  obtain ⟨u,v,t,e⟩ := w19facts
  unfold K19
  rw [← e,Real.sq_sqrt (mul_nonneg (by linarith) (sq_nonneg _))]

private theorem ub19 (u v : ℝ) (h : u^2+v^2=2) (hv : 1 ≤ v) :
    u*(v-1) ≤ K19 := by
  obtain ⟨l,r,t,e⟩ := w19facts
  apply le_of_sq_le_sq _ (by unfold K19; positivity)
  rw [k19eq]
  have p : 0 ≤ v^2+2*(W19-1)*v+3*W19^2-4*W19-1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr l.le)]
  linarith only [mul_nonneg (sq_nonneg (v-W19)) p,congrArg (fun z => z*(v-1)^2) h,
    congrArg (fun z => z*(v-W19)*(W19-1)) t]

-- p.120 | 第19题上界可达
theorem q19attained : ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 ≤ z ∧ x+y+z=1 ∧
    (x-y)/√(x+y)+(y-z)/√(y+z)+(z-x)/√(z+x)=K19 := by
  obtain ⟨l,r,t,e⟩ := w19facts
  let u := √(2-W19^2)
  have f : u^2=2-W19^2 := Real.sq_sqrt (by linarith)
  have g : u < W19 := by nlinarith
  have p : 0 < (W19+u)/2 := by
    have : 0 < W19 := by linarith
    unfold u; positivity
  have q : 0 < (W19-u)/2 := by linarith
  have s : ((W19+u)/2)^2+((W19-u)/2)^2=1 := by linarith only [f]
  refine ⟨((W19+u)/2)^2,((W19-u)/2)^2,0,by positivity,by positivity,le_rfl,by linarith,?_⟩
  rw [s,Real.sqrt_one,div_one,sub_zero,add_zero,zero_add,zero_sub,Real.sqrt_sq q.le,Real.sqrt_sq p.le,
    neg_div, show ((W19-u)/2)^2/((W19-u)/2)=(W19-u)/2 by rw [sq,mul_div_cancel_right₀ _ q.ne'],
    show ((W19+u)/2)^2/((W19+u)/2)=(W19+u)/2 by rw [sq,mul_div_cancel_right₀ _ p.ne']]
  have w : u*(W19-1)=K19 := by
    unfold u K19
    rw [← e,Real.sqrt_mul (by linarith),Real.sqrt_sq (by linarith)]
  linarith only [w]

private noncomputable def D19 (a b c : ℝ) :=
    (a-b)*(b-c)*(c-a)*(1/(a*b)+1/(b*c)+1/(c*a))

private theorem right19 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (e : a^2+b^2=c^2) (h : c ≤ 1) : D19 a b c ≤ K19 := by
  have v : 1 ≤ (a+b)/c := by rw [le_div_iff₀ hc]; nlinarith
  have u := ub19 ((b-a)/c) ((a+b)/c) (by field_simp; linarith) v
  have f : D19 a b c = ((b-a)/c*((a+b)/c-1))*c := by
    unfold D19
    field_simp
    linarith only [congrArg (fun z => z*(a-b)*a*b*c^4) e]
  rw [f]
  exact (mul_le_mul_of_nonneg_right u hc.le).trans (mul_le_of_le_one_right (by unfold K19; positivity) h)

private theorem reduce19 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : c ≤ 1) (l : a ≤ c) (m : b ≤ c) (s : c^2 ≤ a^2+b^2) : D19 a b c ≤ K19 := by
  have kn : 0 ≤ K19 := by unfold K19; positivity
  rcases le_or_gt b a with p|p
  · unfold D19
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr p) (sub_nonpos.mpr m))
      (sub_nonneg.mpr l)) (by positivity)) kn
  rcases m.eq_or_lt with q|q
  · subst b; unfold D19; simpa using kn
  let t := a+b-c-√(2*(c-a)*(c-b))
  have w := Real.sq_sqrt (show 0 ≤ 2*(c-a)*(c-b) by
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr l)) (sub_nonneg.mpr m))
  have ht : 0 ≤ t := by
    unfold t
    rw [sub_nonneg]
    apply le_of_sq_le_sq
    · linarith only [s,w]
    · nlinarith
  have i : 0 < a-t := by unfold t; linarith [Real.sqrt_nonneg (2*(c-a)*(c-b))]
  have j : 0 < b-t := by linarith
  have k : 0 < c-t := by linarith
  have e : (a-t)^2+(b-t)^2=(c-t)^2 := by unfold t; linarith only [w]
  refine le_trans ?_ (right19 _ _ _ i j k e (by linarith))
  unfold D19
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr p.le) (sub_nonpos.mpr m)) (sub_nonneg.mpr l))
  have f (x y : ℝ) (hx : 0 < x-t) (hy : 0 < y-t) : 1/(x*y) ≤ 1/((x-t)*(y-t)) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul (by linarith) (by linarith) hy.le (by linarith))
  exact add_le_add (add_le_add (f a b i j) (f b c j k)) (f c a k i)

-- p.120 | 第9章 第19题
theorem q19 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x+y+z=1)
    (i : 0 < y+z) (j : 0 < z+x) (k : 0 < x+y) :
    (x-y)/√(x+y)+(y-z)/√(y+z)+(z-x)/√(z+x) ≤ K19 := by
  let a := √(y+z)
  let b := √(z+x)
  let c := √(x+y)
  have ha : 0 < a := Real.sqrt_pos.mpr i
  have hb : 0 < b := Real.sqrt_pos.mpr j
  have hc : 0 < c := Real.sqrt_pos.mpr k
  have u : a^2=y+z := Real.sq_sqrt i.le
  have v : b^2=z+x := Real.sq_sqrt j.le
  have w : c^2=x+y := Real.sq_sqrt k.le
  have e : (x-y)/c+(y-z)/a+(z-x)/b = D19 a b c := by
    rw [show x-y=b^2-a^2 by linarith,show y-z=c^2-b^2 by linarith,show z-x=a^2-c^2 by linarith]
    unfold D19
    field_simp
    ring
  refine e.le.trans ?_
  have rot (l m n : ℝ) : D19 l m n=D19 m n l := by unfold D19; ring
  rcases le_total a c with l|l
  · rcases le_total b c with m|m
    · exact reduce19 a b c ha hb hc (by nlinarith) l m (by linarith)
    rw [rot,rot]
    exact reduce19 c a b hc ha hb (by nlinarith) m (l.trans m) (by linarith)
  rcases le_total b a with m|m
  · rw [rot]
    exact reduce19 b c a hb hc ha (by nlinarith) m l (by linarith)
  rw [rot,rot]
  exact reduce19 c a b hc ha hb (by nlinarith) (l.trans m) m (by linarith)


end PartC

#print axioms PartC.q3
#print axioms PartC.q3print
#print axioms PartC.q12
#print axioms PartC.q13
#print axioms PartC.q24
#print axioms PartC.q25
#print axioms PartC.q28
#print axioms PartC.q29
#print axioms PartC.q6
#print axioms PartC.q16
#print axioms PartC.q26
#print axioms PartC.q27
#print axioms PartC.q31
#print axioms PartC.q4
#print axioms PartC.q8
#print axioms PartC.q22
#print axioms PartC.q7
#print axioms PartC.q30
#print axioms PartC.q37
#print axioms PartC.q21
#print axioms PartC.q33
#print axioms PartC.q36
#print axioms PartC.q41
#print axioms PartC.q11
#print axioms PartC.q17
#print axioms PartC.q14
#print axioms PartC.q15
#print axioms PartC.q23
#print axioms PartC.q18
#print axioms PartC.q10
#print axioms PartC.q9
#print axioms PartC.q5
#print axioms PartC.q20
#print axioms PartC.q35
#print axioms PartC.q39
#print axioms PartC.q40
#print axioms PartC.q32
#print axioms PartC.q38
#print axioms PartC.q34
#print axioms PartC.q19attained
#print axioms PartC.q19
