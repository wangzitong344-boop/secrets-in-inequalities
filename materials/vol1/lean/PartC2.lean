import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
namespace PartC2
open Real Finset
def gap1 (a b c : ℝ) := 12*(a+b+c)^6-729*((a^2-a*b+b^2) * (b^2-b*c+c^2) * (c^2-c*a+a^2))
private theorem case1_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap1 (x+y+z) (y+z) z := by
  unfold gap1
  rcases le_total y x with h | h
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
private theorem case1_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap1 (y+z) (x+y+z) z := by
  unfold gap1
  rcases le_total y x with h | h
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
private theorem nonneg1 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap1 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap1 u v w := by
    rcases le_total v u with h | h
    · convert case1_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case1_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap1
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap1
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap1
      ring
-- p.109 | 第9章 第1题
theorem q1 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+b+c=3) : ((a^2-a*b+b^2) * (b^2-b*c+c^2) * (c^2-c*a+a^2)) ≤ 12 := by
  have g := nonneg1 a b c ha hb hc
  unfold gap1 at g
  rw [h] at g
  linarith only [g]
def gap45 (a b c : ℝ) := (((2*b+a)^2)*(c^2)*(a^2) + ((2*c+b)^2)*(a^2)*(b^2) + ((2*a+c)^2)*(b^2)*(c^2))*(a*b+b*c+c*a) - 9*(a+b+c)^2*((b^2) * (c^2) * (a^2))
private theorem case45_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap45 (x+y+z) (y+z) z := by
  unfold gap45
  ring_nf
  positivity
private theorem case45_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap45 (y+z) (x+y+z) z := by
  unfold gap45
  ring_nf
  positivity
private theorem nonneg45 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap45 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap45 u v w := by
    rcases le_total v u with h | h
    · convert case45_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case45_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap45
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap45
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap45
      ring
-- p.138 | 第9章 第45题
theorem q45 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 9*(a+b+c)^2/(a*b+b*c+c*a) ≤ ((2+a/b)^2 + (2+b/c)^2 + (2+c/a)^2) := by
  have g := nonneg45 a b c ha.le hb.le hc.le
  unfold gap45 at g
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]
def gap56 (a b c : ℝ) := (a^2*c + b^2*a + c^2*b)^2*(a*b+b*c+c*a) - 9*(a^2+b^2+c^2)*(a*b*c)^2
private theorem case56_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap56 (x+y+z) (y+z) z := by
  unfold gap56
  ring_nf
  positivity
private theorem case56_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap56 (y+z) (x+y+z) z := by
  unfold gap56
  ring_nf
  positivity
private theorem nonneg56 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap56 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap56 u v w := by
    rcases le_total v u with h | h
    · convert case56_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case56_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap56
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap56
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap56
      ring
-- p.148 | 第9章 第56题
theorem q56 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 3*√((a^2+b^2+c^2)/(a*b+b*c+c*a)) ≤ a/b+b/c+c/a := by
  have g := nonneg56 a b c ha.le hb.le hc.le
  unfold gap56 at g
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]
def gap59 (a b c : ℝ) := (a+b+c)*((a+4*b+4*c) * (b+4*c+4*a) * (c+4*a+4*b)) - 9*((a*b)*(b+4*c+4*a)*(c+4*a+4*b) + (b*c)*(c+4*a+4*b)*(a+4*b+4*c) + (c*a)*(a+4*b+4*c)*(b+4*c+4*a))
private theorem case59_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap59 (x+y+z) (y+z) z := by
  unfold gap59
  rcases le_total y x with h | h
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
  · obtain ⟨t0, ht0, he⟩ := exists_nonneg_add_of_le h
    rw [← he]
    ring_nf
    positivity
private theorem case59_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap59 (y+z) (x+y+z) z := by
  unfold gap59
  ring_nf
  positivity
private theorem nonneg59 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap59 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap59 u v w := by
    rcases le_total v u with h | h
    · convert case59_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case59_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap59
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap59
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap59
      ring
-- p.152 | 第9章 第59题
theorem q59 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (i : 0 < a+4*b+4*c) (j : 0 < b+4*c+4*a) (k : 0 < c+4*a+4*b) : (a*b/(a+4*b+4*c) + b*c/(b+4*c+4*a) + c*a/(c+4*a+4*b)) ≤ (a+b+c)/9 := by
  have g := nonneg59 a b c ha hb hc
  unfold gap59 at g
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [g]
def gap46 (a b c : ℝ) := (a^2+b^2+c^2)*((a^2+b^2+c^2)-(a*b+b*c+c*a))-(a^2*(b-c)^2 + b^2*(c-a)^2 + c^2*(a-b)^2)
private theorem case46_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap46 (x+y+z) (y+z) z := by
  unfold gap46
  ring_nf
  positivity
private theorem case46_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap46 (y+z) (x+y+z) z := by
  unfold gap46
  ring_nf
  positivity
private theorem nonneg46 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap46 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap46 u v w := by
    rcases le_total v u with h | h
    · convert case46_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case46_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap46
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap46
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap46
      ring
def gap47 (a b c : ℝ) := (a*(a^2+c^2-b^2) + b*(b^2+a^2-c^2) + c*(c^2+b^2-a^2))-3*a*b*c
private theorem case47_0 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap47 (x+y+z) (y+z) z := by
  unfold gap47
  ring_nf
  positivity
private theorem case47_1 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ gap47 (y+z) (x+y+z) z := by
  unfold gap47
  ring_nf
  positivity
private theorem nonneg47 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ gap47 a b c := by
  have aux (u v w : ℝ) (hw : 0 ≤ w) (hu : w ≤ u) (hv : w ≤ v) : 0 ≤ gap47 u v w := by
    rcases le_total v u with h | h
    · convert case47_0 (u-v) (v-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hv) hw using 2 <;> ring
    · convert case47_1 (v-u) (u-w) w (sub_nonneg.mpr h) (sub_nonneg.mpr hu) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · convert aux c a b hb j (j.trans h) using 1
      unfold gap47
      ring
  · rcases le_total a b with j | j
    · convert aux b c a ha j h using 1
      unfold gap47
      ring
    · convert aux c a b hb (j.trans h) j using 1
      unfold gap47
      ring

-- p.144 | 第9章 第52题
theorem q52 (a b c : ℝ) : 3*(a^3*b+b^3*c+c^3*a) ≤ (a^2+b^2+c^2)^2 := by
  linarith only [sq_nonneg (a^2-2*a*b+b*c-c^2+c*a),sq_nonneg (b^2-2*b*c+c*a-a^2+a*b),
    sq_nonneg (c^2-2*c*a+a*b-b^2+b*c)]

-- p.141 | 第9章 第48题
theorem q48 (a b c x y z : ℝ) (h : (a+b+c)*(x+y+z)=3)
    (g : (a^2+b^2+c^2)*(x^2+y^2+z^2)=4) : 0 ≤ a*x+b*y+c*z := by
  let A := (a^2+b^2+c^2)*(x+y+z)^2
  let B := (x^2+y^2+z^2)*(a+b+c)^2
  have e : A*B=36 := by
    unfold A B
    rw [show (a^2+b^2+c^2)*(x+y+z)^2*((x^2+y^2+z^2)*(a+b+c)^2)=
      ((a^2+b^2+c^2)*(x^2+y^2+z^2))*((a+b+c)*(x+y+z))^2 by ring,g,h]
    norm_num
  have t : 12 ≤ A+B := by
    have p : 0 ≤ A+B := by unfold A B; positivity
    nlinarith [sq_nonneg (A-B)]
  have u : (3*(a*x+b*y+c*z)-(a+b+c)*(x+y+z))^2 ≤
      9*((a^2+b^2+c^2)*(x^2+y^2+z^2))+((a+b+c)*(x+y+z))^2-3*(A+B) := by
    unfold A B
    linarith only [sq_nonneg (a*(y-z)+b*(z-x)+c*(x-y))]
  rw [h,g] at u
  nlinarith only [t,u,sq_nonneg (a*x+b*y+c*z)]

-- p.145 | 第9章 第53题
theorem q53 (a b c : ℝ) (h : a^2+b^2+c^2=9) : 3*min a (min b c) ≤ 1+a*b*c := by
  have aux (x y z : ℝ) (s : x^2+y^2+z^2=9) (l : x ≤ y) (r : x ≤ z) :
      3*x ≤ 1+x*y*z := by
    rcases le_total x 0 with u|u
    · linarith only [mul_nonneg (sq_nonneg (x+1)) (show 0 ≤ 2-x by linarith),
        mul_nonneg (neg_nonneg.mpr u) (sq_nonneg (y-z)),congrArg (fun w => x*w) s]
    have p : 0 ≤ x*y*z := by
      have : 0 ≤ y := u.trans l
      have : 0 ≤ z := u.trans r
      positivity
    rcases le_total (3*x) 1 with v|v
    · linarith
    have low : x^4*(9-2*x^2) ≤ (x*y*z)^2 := by
      linarith only [mul_nonneg (sq_nonneg x) (mul_nonneg (show 0 ≤ y^2-x^2 by nlinarith)
        (show 0 ≤ z^2-x^2 by nlinarith)),congrArg (fun w => x^4*w) s]
    have f : (3*x-1)^2 ≤ x^4*(9-2*x^2) := by
      rcases le_total x (4/3) with m|m
      · have t : 3*x-1 ≤ 9/4*x^2 := by linarith only [sq_nonneg (3*x-2)]
        linarith only [pow_le_pow_left₀ (show 0 ≤ 3*x-1 by linarith) t 2,
          mul_nonneg (show 0 ≤ x^4 by positivity) (show 0 ≤ 9-2*x^2-(9/4)^2 by nlinarith)]
      have t : 3*x-1 ≤ 27/16*x^2 := by nlinarith [sq_nonneg (x-4/3)]
      linarith only [pow_le_pow_left₀ (show 0 ≤ 3*x-1 by linarith) t 2,
        mul_nonneg (show 0 ≤ x^4 by positivity) (show 0 ≤ 9-2*x^2-(27/16)^2 by nlinarith)]
    linarith only [le_of_sq_le_sq (f.trans low) p]
  rcases le_total a (min b c) with l|l
  · rw [min_eq_left l]
    exact aux a b c h (le_min_iff.mp l).1 (le_min_iff.mp l).2
  rw [min_eq_right l]
  rcases le_total b c with m|m
  · rw [min_eq_left m] at l ⊢
    linarith only [aux b c a (by linarith) m l]
  rw [min_eq_right m] at l ⊢
  linarith only [aux c a b (by linarith) l m]

-- p.151 | 第9章 第58题
theorem q58 {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i)
    (h : ∑ i, 1/(1+x i) = (n:ℝ)/2) :
    (n:ℝ)^2/2 ≤ ∑ i, ∑ j, 1/(x i+x j) := by
  let f (i : Fin n) := 1/(1+x i)
  have aux (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      4*(1/(1+a))*(1/(1+b))-4*((1/(1+a))*(1/(1+b))^2+(1/(1+a))^2*(1/(1+b))
        -2*(1/(1+a))^2*(1/(1+b))^2) ≤ 1/(a+b) := by
    let r := 2/((1+a)*(1+b))
    have u : 2*r-(a+b)*r^2 ≤ 1/(a+b) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [sq_nonneg (1-(a+b)*r)]
    refine le_trans (le_of_eq ?_) u
    unfold r
    field_simp
    ring
  have t (i j : Fin n) : 4*f i*f j-4*(f i*(f j)^2+(f i)^2*f j-2*(f i)^2*(f j)^2) ≤ 1/(x i+x j) :=
    aux _ _ (hx i) (hx j)
  refine le_trans ?_ (sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => t i j)))
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  change ∑ i, f i = (n:ℝ)/2 at h
  rw [h]
  linarith only [sq_nonneg ((∑ i, (f i)^2)-(n:ℝ)/4)]

-- p.155 | 第9章 第63题
theorem q63 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (i : 0 < a^2+b*c) (j : 0 < b^2+c*a) (k : 0 < c^2+a*b) :
    2 ≤ a*(b+c)/(a^2+b*c)+b*(c+a)/(b^2+c*a)+c*(a+b)/(c^2+a*b) := by
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg ((a-b)*(b-c)*(c-a)),sq_nonneg (a*b*c),
    show 0 ≤ a*b*c*(a^2*(b+c)+b^2*(c+a)+c^2*(a+b)) by positivity]

private theorem cubeC (x y : ℝ) (h : x^3 ≤ y^3) : x ≤ y := by
  by_contra n
  have p := lt_of_not_ge n
  have t : 0 < x^2+x*y+y^2 := by linarith only [sq_pos_of_pos (sub_pos.mpr p),sq_nonneg (x+y)]
  linarith only [mul_pos (sub_pos.mpr p) t,h]

private theorem amC (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27*x*y*z ≤ (x+y+z)^3 := by
  linarith only [mul_nonneg (show 0 ≤ x+y+z by positivity)
      (show 0 ≤ x^2+y^2+z^2-x*y-y*z-z*x by linarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]),
    mul_nonneg hx (sq_nonneg (y-z)),mul_nonneg hy (sq_nonneg (z-x)),mul_nonneg hz (sq_nonneg (x-y))]

-- p.110 | 第9章 第2题
theorem q2 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    9/(1+a*b*c) ≤ (1/a+1/b+1/c)*(1/(1+a)+1/(1+b)+1/(1+c)) := by
  let k := (a*b*c)^((↑(3:ℕ) : ℝ)⁻¹)
  have hk : 0 < k := by unfold k; positivity
  have e : k^3=a*b*c := Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  have u : 3*k ≤ a+b+c := by
    apply cubeC
    rw [mul_pow,e]
    linarith only [amC a b c ha.le hb.le hc.le]
  have v : 3*k^2 ≤ a*b+b*c+c*a := by
    apply cubeC
    rw [mul_pow,pow_right_comm k 2 3,e]
    linarith only [amC (a*b) (b*c) (c*a) (by positivity) (by positivity) (by positivity)]
  let q := a*b+b*c+c*a
  let s := a+b+c
  have l : 0 ≤ 2*(1+k^3)-3*k := by linarith only [mul_nonneg hk.le (sq_nonneg (k-1)),sq_nonneg (2*k-5/4)]
  have t : 0 ≤ 2*q*(1+k^3)-9*k^3 := by
    unfold q
    linarith only [mul_nonneg (sq_nonneg k) l,mul_le_mul_of_nonneg_right v (show 0 ≤ 1+k^3 by positivity)]
  have w : 0 ≤ q*(3+2*s+q)*(1+k^3)-9*k^3*(1+s+q+k^3) := by
    have n : 0 ≤ (3+6*k+6*k^2)*(1+k^3)-9*k^3 := by
      linarith only [show 0 ≤ 3+6*k+6*k^2*(k^3+k^2-k+1) by
        have : 0 ≤ k^3+k^2-k+1 := by nlinarith [sq_nonneg (k-1),pow_pos hk 3]
        positivity]
    change 3*k^2 ≤ q at v
    change 3*k ≤ s at u
    linarith only [mul_nonneg t (sub_nonneg.mpr u),mul_nonneg n (sub_nonneg.mpr v),
      mul_nonneg (sq_nonneg (q-3*k^2)) (show 0 ≤ 1+k^3 by positivity),
      mul_nonneg (sq_nonneg (k-1)) (show 0 ≤ k^2*(k+1)^3 by positivity)]
  rw [e] at w
  unfold q s at w
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [w]

noncomputable def cubeRootC (x : ℝ) : ℝ :=
    if 0 ≤ x then x^((↑(3:ℕ) : ℝ)⁻¹) else -((-x)^((↑(3:ℕ) : ℝ)⁻¹))

private theorem rootC (x : ℝ) : (cubeRootC x)^3=x := by
  unfold cubeRootC
  split_ifs with h
  · exact Real.rpow_inv_natCast_pow h (by norm_num)
  rw [show ∀ x : ℝ, (-x)^3 = -(x^3) from fun x => by ring, Real.rpow_inv_natCast_pow (by linarith) (by norm_num)]
  ring

-- p.143 | 第9章 第51题
theorem q51 (a b c : ℝ) :
    0 ≤ cubeRootC (2*a^2-b*c)+cubeRootC (2*b^2-c*a)+cubeRootC (2*c^2-a*b) := by
  let x := cubeRootC (2*a^2-b*c)
  let y := cubeRootC (2*b^2-c*a)
  let z := cubeRootC (2*c^2-a*b)
  have hx : x^3=2*a^2-b*c := rootC _
  have hy : y^3=2*b^2-c*a := rootC _
  have hz : z^3=2*c^2-a*b := rootC _
  have s : 0 ≤ x^3+y^3+z^3 := by
    linarith only [hx,hy,hz,sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a),sq_nonneg a,sq_nonneg b,sq_nonneg c]
  have f (u v w : ℝ) : 0 ≤ 2*u^2-v*w+4*(2*v^2-w*u+2*w^2-u*v) := by
    linarith only [sq_nonneg (u-v-w),sq_nonneg (v-w),sq_nonneg v,sq_nonneg w]
  have aux (i j k : ℝ) (p : 0 ≤ i^3+j^3+k^3) (q : 0 ≤ i^3+4*(j^3+k^3))
      (u : 0 ≤ j*k) : 0 ≤ i+j+k := by
    suffices -(j+k) ≤ i by linarith
    apply cubeC
    rcases le_total 0 (j+k) with l|l
    · linarith only [mul_nonneg u l,p]
    · linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (j-k)) l,q]
  change 0 ≤ x+y+z
  have r : 0 ≤ y*z ∨ 0 ≤ z*x ∨ 0 ≤ x*y := by
    rcases le_total 0 x with i|i <;> rcases le_total 0 y with j|j <;> rcases le_total 0 z with k|k
    all_goals first | exact Or.inl (mul_nonneg j k) | exact Or.inr (Or.inl (mul_nonneg k i))
                    | exact Or.inr (Or.inr (mul_nonneg i j)) | exact Or.inl (mul_nonneg_of_nonpos_of_nonpos j k)
                    | exact Or.inr (Or.inl (mul_nonneg_of_nonpos_of_nonpos k i))
                    | exact Or.inr (Or.inr (mul_nonneg_of_nonpos_of_nonpos i j))
  rcases r with p|p|p
  · exact aux x y z s (by linarith only [hx,hy,hz,f a b c]) p
  · linarith only [aux y z x (by linarith only [s]) (by linarith only [hx,hy,hz,f b c a]) p]
  · linarith only [aux z x y (by linarith only [s]) (by linarith only [hx,hy,hz,f c a b]) p]

private theorem root42 (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (p : 0 < u+2*v) :
    1+u/(u+2*v) ≤ √2*√((2*u+v)/(u+2*v)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (mul_nonneg hu hv) p.le]

private theorem am42 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a^3+b^3+c^3-3*a*b*c := by
  linarith only [mul_nonneg (show 0 ≤ a+b+c by positivity)
    (show 0 ≤ a^2+b^2+c^2-a*b-b*c-c*a by linarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)])]

-- p.136 | 第9章 第42题
theorem q42a (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (i : 0 < a^2+2*(b*c)) (j : 0 < b^2+2*(c*a)) (k : 0 < c^2+2*(a*b)) :
    2*√2 ≤ √((2*a^2+b*c)/(a^2+2*(b*c)))+√((2*b^2+c*a)/(b^2+2*(c*a)))+√((2*c^2+a*b)/(c^2+2*(a*b))) := by
  have t : 1 ≤ a^2/(a^2+2*(b*c))+b^2/(b^2+2*(c*a))+c^2/(c^2+2*(a*b)) := by
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith only [am42 (a*b) (b*c) (c*a) (by positivity) (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < √2 by positivity)
  linarith only [t,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),root42 _ _ (sq_nonneg a) (by positivity) i,
    root42 _ _ (sq_nonneg b) (by positivity) j,root42 _ _ (sq_nonneg c) (by positivity) k]

-- p.136 | 第9章 第42题
theorem q42b (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (i : 0 < b*c+2*a^2) (j : 0 < c*a+2*b^2) (k : 0 < a*b+2*c^2) :
    2*√2 ≤ √((2*(b*c)+a^2)/(b*c+2*a^2))+√((2*(c*a)+b^2)/(c*a+2*b^2))+√((2*(a*b)+c^2)/(a*b+2*c^2)) := by
  have t : 1 ≤ b*c/(b*c+2*a^2)+c*a/(c*a+2*b^2)+a*b/(a*b+2*c^2) := by
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg (show 0 ≤ a*b*c by positivity) (am42 a b c ha hb hc)]
  apply le_of_mul_le_mul_left _ (show 0 < √2 by positivity)
  linarith only [t,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),root42 _ _ (by positivity) (sq_nonneg a) i,
    root42 _ _ (by positivity) (sq_nonneg b) j,root42 _ _ (by positivity) (sq_nonneg c) k]

-- p.139 | 第9章 第46题
theorem q46 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a^2+b^2+c^2=3)
    (i : 0 < 3-a*b) (j : 0 < 3-b*c) (k : 0 < 3-c*a)
    (l : 0 < 3-a^2) (m : 0 < 3-b^2) (n : 0 < 3-c^2) :
    3 ≤ 1/(3-a*b)+1/(3-b*c)+1/(3-c*a)+1/(3-a^2)+1/(3-b^2)+1/(3-c^2) := by
  let s := a*b+b*c+c*a+(a^2+b^2+c^2)
  have hs : 0 < s := by unfold s; rw [h]; positivity
  have aux (x : ℝ) (hx : 0 ≤ x) (p : 0 < 3-x) :
      s^2+6*s*x-9*x*(3-x) ≤ 3*s^2*(1/(3-x)) := by
    rw [← mul_div_assoc,le_div_iff₀ p]
    linarith only [mul_nonneg hx (sq_nonneg (s-3*(3-x)))]
  have g := nonneg46 a b c ha hb hc
  unfold gap46 at g
  apply le_of_mul_le_mul_left _ (show 0 < 3*s^2 by positivity)
  have w : 0 ≤ s^2-3*(3*s-(a^4+b^4+c^4+a^2*b^2+b^2*c^2+c^2*a^2)) := by
    unfold s
    linarith only [g,congrArg (fun t => t*(a*b+b*c+c*a+a^2+b^2+c^2)) h]
  have u : s*(a*b+b*c+c*a+a^2+b^2+c^2)=s^2 := by unfold s; ring
  have v : a*b+b*c+c*a+a^2+b^2+c^2=s := by unfold s; ring
  linear_combination 3*w - 6*u + 27*v + aux (a*b) (by positivity) i + aux (b*c) (by positivity) j +
    aux (c*a) (by positivity) k + aux (a^2) (sq_nonneg a) l + aux (b^2) (sq_nonneg b) m + aux (c^2) (sq_nonneg c) n

-- p.140 | 第9章 第47题
theorem q47 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    3/√(2*a*b*c) ≤ 1/(a*√(a+b))+1/(b*√(b+c))+1/(c*√(c+a)) := by
  let x := 1/(a*√(a+b))
  let y := 1/(b*√(b+c))
  let z := 1/(c*√(c+a))
  have t : 3 ≤ 2*a*b*c*(x*y+y*z+z*x) := by
    have u := nonneg47 (√(b+c)) (√(c+a)) (√(a+b)) (by positivity) (by positivity) (by positivity)
    unfold gap47 at u
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at u
    have e : 2*a*b*c*(x*y+y*z+z*x)=(2*c*√(c+a)+2*a*√(a+b)+2*b*√(b+c))/(√(b+c)*√(c+a)*√(a+b)) := by
      unfold x y z
      field_simp
      ring
    rw [e,le_div_iff₀ (by positivity)]
    linarith only [u]
  change _ ≤ x+y+z
  apply le_of_sq_le_sq _ (by unfold x y z; positivity)
  rw [div_pow, Real.sq_sqrt (by positivity),div_le_iff₀ (by positivity)]
  linarith only [t,mul_nonneg (show 0 ≤ 2*a*b*c by positivity)
    (show 0 ≤ (x+y+z)^2-3*(x*y+y*z+z*x) by linarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)])]

-- p.137 | 第9章 第43题
theorem q43 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+b+c=1) :
    √(a+(b-c)^2/12)+√(b+(c-a)^2/12)+√(c+(a-b)^2/12) ≤ √3 := by
  have aux (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (l : z ≤ x) (m : z ≤ y)
      (s : x+y+z=1) :
      √(x+(y-z)^2/12)+√(y+(z-x)^2/12)+√(z+(x-y)^2/12) ≤ √3 := by
    let p := √(x+(y-z)^2/12)
    let q := √(y+(z-x)^2/12)
    have u : p^2=x+(y-z)^2/12 := Real.sq_sqrt (by positivity)
    have v : q^2=y+(z-x)^2/12 := Real.sq_sqrt (by positivity)
    have w : (√3)^2=3 := Real.sq_sqrt (by norm_num)
    have k : 2*p*q ≤ x+y+(x-z)*(y-z)/6 := by
      have t := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr m)
      apply le_of_sq_le_sq _ (by linarith)
      rw [mul_pow,mul_pow,u,v]
      linarith only [mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ 3-x-y+z by linarith)]
    have i : p+q ≤ (5-3*z)*√3/6 := by
      apply le_of_sq_le_sq _ (by
        have : 0 ≤ 5-3*z := by linarith
        positivity)
      rw [div_pow,mul_pow,w]
      linarith only [u,v,k,s,congrArg (fun r : ℝ => r^2) s,congrArg (fun r => r*z) s]
    have j : √(z+(x-y)^2/12) ≤ (1+3*z)*√3/6 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [div_pow,mul_pow,w,Real.sq_sqrt (by positivity)]
      linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr m),
        congrArg (fun r : ℝ => r^2) s,congrArg (fun r => r*z) s]
    exact (add_le_add i j).trans (by linarith)
  rcases le_total c a with l|l
  · rcases le_total c b with m|m
    · exact aux a b c ha hb hc l m h
    linarith only [aux c a b hc ha hb m (m.trans l) (by linarith)]
  rcases le_total a b with m|m
  · linarith only [aux b c a hb hc ha m l (by linarith)]
  linarith only [aux c a b hc ha hb (m.trans l) m (by linarith)]

-- p.154 | 第9章 第62题
theorem q62 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a^2+b^2+c^2=3) :
    a/(b+2)+b/(c+2)+c/(a+2) ≤ 1 := by
  have aux (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (s : x^2+y^2+z^2=3)
      (m : (y-x)*(y-z) ≤ 0) : x*y^2+y*z^2+z*x^2 ≤ 2+x*y*z := by
    linarith only [mul_nonpos_of_nonneg_of_nonpos hx m,congrArg (fun r => y*r) s,
      mul_nonneg (sq_nonneg (y-1)) (show 0 ≤ y+2 by positivity)]
  have p : a*b^2+b*c^2+c*a^2 ≤ 2+a*b*c := by
    rcases le_total a b with i|i <;> rcases le_total b c with j|j <;> rcases le_total c a with k|k
    all_goals first
      | exact aux a b c ha hb h (by nlinarith)
      | linarith only [aux b c a hb hc (by linarith) (by nlinarith)]
      | linarith only [aux c a b hc ha (by linarith) (by nlinarith)]
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith only [h,p]

private theorem fourC (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    256*x*y*z*w ≤ (x+y+z+w)^4 := by
  have u : 16*x*y*z*w ≤ ((x+y)*(z+w))^2 := by
    linarith only [mul_le_mul (show 4*x*y ≤ (x+y)^2 by nlinarith [sq_nonneg (x-y)])
      (show 4*z*w ≤ (z+w)^2 by nlinarith [sq_nonneg (z-w)]) (by positivity) (sq_nonneg _)]
  linarith only [u,pow_le_pow_left₀ (show 0 ≤ 4*(x+y)*(z+w) by positivity)
    (show 4*(x+y)*(z+w) ≤ (x+y+z+w)^2 by linarith only [sq_nonneg (x+y-z-w)]) 2]

-- p.141 | 第9章 第49题
theorem q49 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a+b+c+d=4) :
    4 ≤ √((a+1)/(a*b+1))+√((b+1)/(b*c+1))+√((c+1)/(c*d+1))+√((d+1)/(d*a+1)) := by
  have t := fourC a b c d ha hb hc hd
  rw [h] at t
  have w : a*b*c*d ≤ 1 := by linarith
  have l : a*b+b*c+c*d+d*a ≤ 4 := by
    linarith only [congrArg (fun r : ℝ => r^2) h,sq_nonneg (a+c-b-d)]
  have i : a*b*c*d+(a*b*c*d)^2 ≤ a*c+b*d := by
    have u : 2*a*b*c*d ≤ a*c+b*d := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left w (show 0 ≤ a*b*c*d by positivity),sq_nonneg (a*c-b*d)]
    linarith only [u,mul_le_mul_of_nonneg_left w (show 0 ≤ a*b*c*d by positivity)]
  have j : a*b^2*c+b*c^2*d+c*d^2*a+d*a^2*b ≤ 4 := by
    linarith only [pow_le_pow_left₀ (by positivity) l 2,sq_nonneg (a*b+c*d-b*c-d*a)]
  have k : a*b*c*d*(a*b+b*c+c*d+d*a) ≤ a*b*c+b*c*d+c*d*a+d*a*b := by
    apply le_of_sq_le_sq _ (by positivity)
    have v := mul_le_mul w l (by positivity) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ a*b*c*d*(a*b+b*c+c*d+d*a) by positivity),
      sq_nonneg (a*b*c+c*d*a-b*c*d-d*a*b)]
  have p : 1 ≤ √((a+1)/(a*b+1))*√((b+1)/(b*c+1))*√((c+1)/(c*d+1))*√((d+1)/(d*a+1)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith only [i,j,k,h]
  have aux (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
      (s : 1 ≤ x*y*z*w) : 4 ≤ x+y+z+w := by
    by_contra q
    linarith only [s,fourC x y z w hx hy hz hw,pow_lt_pow_left₀ (lt_of_not_ge q)
      (by positivity) (show 4 ≠ 0 by norm_num)]
  exact aux _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity) p

private theorem f54 (x : ℝ) (hx : 0 ≤ x) : (1+x^3)/(1+x^4) ≤ 11/10 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sq_nonneg (22*x-15)) (show 0 ≤ 484*x^2+220*x+75 by positivity)]

-- p.146 | 第9章 第54题
theorem q54 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a+b+c+d=4) : (1+a^3)*(1+b^3)*(1+c^3)*(1+d^3) ≤ (1+a^4)*(1+b^4)*(1+c^4)*(1+d^4) := by
  have large (x : ℝ) (hx : 9/5 ≤ x) : (1+x^3)/(1+x^4) ≤ 7/10 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    obtain ⟨r,hr,e⟩ := exists_nonneg_add_of_le hx
    rw [← e,← sub_nonneg]
    ring_nf
    positivity
  have small (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 9/5) : (1+x^3)/(1+x^4) ≤ (3-x)/2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have t : 0 ≤ 1+x+x^2-x^3 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ x^2+4/5*x+11/25 by positivity)]
    linarith only [mul_nonneg (sq_nonneg (x-1)) t]
  let f (x : ℝ) := (1+x^3)/(1+x^4)
  have g : f a+f b+f c+f d ≤ 4 := by
    unfold f
    rcases le_total (9/5) a with i|i
    · linarith only [large a i,f54 b hb,f54 c hc,f54 d hd]
    rcases le_total (9/5) b with j|j
    · linarith only [large b j,f54 a ha,f54 c hc,f54 d hd]
    rcases le_total (9/5) c with k|k
    · linarith only [large c k,f54 b hb,f54 a ha,f54 d hd]
    rcases le_total (9/5) d with l|l
    · linarith only [large d l,f54 b hb,f54 c hc,f54 a ha]
    linarith only [h,small a ha i,small b hb j,small c hc k,small d hd l]
  have aux (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
      (h : x+y+z+w ≤ 4) : x*y*z*w ≤ 1 := by
    have u : 16*x*y*z*w ≤ ((x+y)*(z+w))^2 := by
      linarith only [mul_le_mul (show 4*x*y ≤ (x+y)^2 by nlinarith [sq_nonneg (x-y)])
        (show 4*z*w ≤ (z+w)^2 by nlinarith [sq_nonneg (z-w)]) (by positivity) (sq_nonneg _)]
    have v : (x+y)*(z+w) ≤ 4 := by
      linarith only [pow_le_pow_left₀ (by positivity) h 2,sq_nonneg (x+y-z-w)]
    linarith only [u,pow_le_pow_left₀ (by positivity) v 2]
  unfold f at g
  have p := aux _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity) g
  rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_le_iff₀ (by positivity),one_mul] at p
  exact p

private theorem three60 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a*b*c ≤ 1) :
    3 ≤ (a+3)/(a+1)^2+(b+3)/(b+1)^2+(c+3)/(c+1)^2 := by
  let f (x : ℝ) := (1-x)/(x+1)
  have t (x : ℝ) (hx : 0 < x) : -1 ≤ f x ∧ f x ≤ 1 := by
    unfold f
    rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> linarith
  have e (x : ℝ) (hx : 0 < x) : 2*((x+3)/(x+1)^2) = 2+3*f x+(f x)^2 := by
    unfold f
    field_simp
    ring
  have p : 0 ≤ f a+f b+f c+f a*f b*f c := by
    rw [show f a+f b+f c+f a*f b*f c=4*(1-a*b*c)/((a+1)*(b+1)*(c+1)) by unfold f; field_simp; ring]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) (by positivity)
  have r (x y z : ℝ) (hz : -1 ≤ z ∧ z ≤ 1) : 2*x*y*z ≤ x^2+y^2 := by
    rcases le_total 0 (x*y) with l|l
    · linarith only [sq_nonneg (x-y),mul_le_mul_of_nonneg_left hz.2 l]
    linarith only [sq_nonneg (x+y),mul_le_mul_of_nonpos_left hz.1 l]
  linarith only [p,e a ha,e b hb,e c hc,r (f a) (f b) (f c) (t c hc),
    r (f b) (f c) (f a) (t a ha),r (f c) (f a) (f b) (t b hb)]

-- p.153 | 第9章 第60题
theorem q60 {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hn : 3 ≤ n) (hp : ∏ i, a i=1) :
    3 ≤ ∑ i, (a i+3)/(a i+1)^2 := by
  suffices aux : ∀ s : Finset (Fin n), 3 ≤ s.card → ∏ i ∈ s, a i ≤ 1 →
      3 ≤ ∑ i ∈ s, (a i+3)/(a i+1)^2 by
    exact aux univ (by simpa using hn) hp.le
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro m h
    rcases m.eq_or_lt with l|l
    · obtain ⟨x,y,z,i,j,k,rfl⟩ := Finset.card_eq_three.mp l.symm
      simp [i,j,k] at h ⊢
      rw [← add_assoc]
      exact three60 _ _ _ (ha x) (ha y) (ha z) (by linarith)
    obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image s a (Finset.card_pos.mp (by omega))
    have t : ∏ i ∈ s.erase x, a i ≤ 1 := by
      rcases le_total (a x) 1 with u|u
      · exact prod_le_one (fun i _ => (ha i).le) (fun i hi => (hmax i (mem_of_mem_erase hi)).trans u)
      rw [← Finset.mul_prod_erase _ a hx] at h
      exact le_trans (le_mul_of_one_le_left (prod_nonneg fun i _ => (ha i).le) u) h
    have g := ih (s.erase x) (erase_ssubset hx) (by rw [card_erase_of_mem hx]; omega) t
    exact g.trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ => by
      have := ha i
      positivity)

private theorem sum44 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (1/√x+1/√y)^2 = (x+y)/(x*y)+2/√(x*y) := by
  rw [add_sq,div_pow,div_pow,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le,Real.sqrt_mul hx.le]
  field_simp
  ring

private theorem edge44 (a : ℝ) (ha : 0 < a) :
    2+1/√2 ≤ 1/√a+(1/√(1/a)+1/√(1/a+a)) := by
  let t := 1/√a+1/√(1/a)
  let r := √(1/a+a)
  have hr : 0 < r := by unfold r; positivity
  have h : t^2=r^2+2 := by
    unfold t r
    rw [sum44 _ _ ha (by positivity),Real.sq_sqrt (by positivity),mul_one_div,div_self ha.ne',Real.sqrt_one]
    ring
  have p : 2 ≤ r^2 := by
    unfold r
    rw [Real.sq_sqrt (by positivity)]
    have u : 2-a ≤ 1/a := by rw [le_div_iff₀ ha]; nlinarith [sq_nonneg (a-1)]
    linarith
  have ht : 2 ≤ t := by nlinarith [show 0 ≤ t by unfold t; positivity]
  have k : (√2)^2=2 := Real.sq_sqrt (by norm_num)
  have m : t ≤ √2*r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,k]
    linarith
  have e : t+2 ≤ √2*r*(√2+r) := by
    linarith only [mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ √2+r by nlinarith [Real.sqrt_nonneg 2])
      (show 0 ≤ √2*r by positivity),ht,m]
  have w : 1/√2-1/r ≤ t-2 := by
    field_simp
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < √2+r by positivity)
    linarith only [h,k,mul_le_mul_of_nonneg_right e (sub_nonneg.mpr ht)]
  unfold t r at w
  linarith

-- p.137 | 第9章 第44题
theorem q44 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (i : 0 < a+b) (j : 0 < b+c) (k : 0 < c+a) (h : a*b+b*c+c*a=1) :
    2+1/√2 ≤ 1/√(a+b)+1/√(b+c)+1/√(c+a) := by
  have aux (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
      (i : 0 < x+y) (j : 0 < y+z) (k : 0 < z+x) (s : x*y+y*z+z*x=1)
      (l : y ≤ x) (m : z ≤ x) :
      2+1/√2 ≤ 1/√(x+y)+1/√(y+z)+1/√(z+x) := by
    let d := y+z
    let u := 1/d
    have hd : 0 < d := j
    have hu : 0 < u := by unfold u; positivity
    have e : d*u=1 := by unfold u; field_simp
    have p : x ≤ u := by
      unfold u d
      rw [le_div_iff₀ j]
      nlinarith
    have f : (x+y)*(z+x)=x^2+1 := by linarith
    have g : u*(u+d)=u^2+1 := by linarith
    have t : 1/√u+1/√(u+d) ≤ 1/√(x+y)+1/√(z+x) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sum44 _ _ hu (by positivity),sum44 _ _ i k,f,g]
      apply add_le_add
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have bnd : 0 ≤ 2*x*u+d*(x+u)-2 := by
          have f : d*x+y*z=1 := by unfold d; linarith
          linarith only [f,e,mul_le_mul l m hz hx,mul_le_mul_of_nonneg_left p hx,sq_nonneg x]
        have r := mul_nonneg (sub_nonneg.mpr p) bnd
        unfold d at r ⊢
        linarith only [r]
      · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (Real.sqrt_le_sqrt (by nlinarith))
    have r := edge44 d hd
    unfold u d at *
    linarith only [t,r]
  rcases le_total b a with l|l
  · rcases le_total c a with m|m
    · exact aux a b c ha hb hc i j k h l m
    linarith only [aux c a b hc ha hb k i j (by linarith) m (l.trans m)]
  rcases le_total c b with m|m
  · linarith only [aux b c a hb hc ha j k i (by linarith) m l]
  linarith only [aux c a b hc ha hb k i j (by linarith) (l.trans m) m]

private noncomputable def P50 (x y : ℝ) := x*y/√(x+y)
private noncomputable def Q50 (x y : ℝ) := 1/√(x+y)

private theorem comp50 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (i : 0 < x+y) (j : 0 < y+z) (_k : 0 < z+x) (h : z ≤ x) :
    P50 y z ≤ P50 x y ∧ Q50 x y ≤ Q50 y z := by
  unfold P50 Q50
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,div_pow,Real.sq_sqrt j.le,Real.sq_sqrt i.le,div_le_div_iff₀ j i]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ y^2*(x*z+y*(x+z)) by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by linarith))

private theorem diag50 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x+y) :
    x+2*√x*√y+(x-y)/2 ≤ 2*(x/√(x+y))^2+4*P50 x y*Q50 x y := by
  unfold P50 Q50
  rw [div_pow,Real.sq_sqrt h.le,← mul_div_assoc 4,div_mul_div_comm,← sq,Real.sq_sqrt h.le]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have t := sq_nonneg (x+y-2*√x*√y)
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hy] at t
  linarith only [mul_nonneg h.le t,t]

-- p.142 | 第9章 第50题
theorem q50 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (i : 0 < a+b) (j : 0 < b+c) (k : 0 < c+a) :
    (√a+√b+√c)/√2 ≤ a/√(a+b)+b/√(b+c)+c/√(c+a) := by
  have aux (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
      (u : 0 < x+y) (v : 0 < y+z) (w : 0 < z+x) (l : z ≤ x) (m : z ≤ y) :
      P50 x y*Q50 x y+P50 y z*Q50 y z+P50 z x*Q50 z x ≤
      P50 x y*Q50 y z+P50 y z*Q50 z x+P50 z x*Q50 x y := by
    have t (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (i : 0 < a+b) (j : 0 < b+c)
        (h : a ≤ c) : P50 a b ≤ P50 b c ∧ Q50 b c ≤ Q50 a b := by
      unfold P50 Q50
      constructor
      · apply le_of_sq_le_sq _ (by positivity)
        rw [div_pow,div_pow,Real.sq_sqrt j.le,Real.sq_sqrt i.le,div_le_div_iff₀ i j]
        linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ b^2*(a*c+b*(a+c)) by positivity)]
      exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by linarith))
    have f := mul_nonneg (sub_nonneg.mpr (t z x y hz hx hy w u m).1)
      (sub_nonneg.mpr (comp50 x y z hx hy hz u v w l).2)
    rcases le_total x y with p|p
    · have g := comp50 y z x hy hz hx v w u p
      linarith only [f,mul_nonneg (sub_nonneg.mpr g.1) (sub_nonneg.mpr g.2)]
    have g := t y z x hy hz hx v w p
    linarith only [f,mul_nonneg (sub_nonneg.mpr g.1) (sub_nonneg.mpr g.2)]
  have g : P50 a b*Q50 a b+P50 b c*Q50 b c+P50 c a*Q50 c a ≤
      P50 a b*Q50 b c+P50 b c*Q50 c a+P50 c a*Q50 a b := by
    rcases le_total c a with l|l
    · rcases le_total c b with m|m
      · exact aux a b c ha hb hc i j k l m
      linarith only [aux c a b hc ha hb k i j m (m.trans l)]
    rcases le_total a b with m|m
    · linarith only [aux b c a hb hc ha j k i m l]
    linarith only [aux c a b hc ha hb k i j (m.trans l) m]
  have e (x y z : ℝ) : P50 x y*Q50 y z=(x/√(x+y))*(y/√(y+z)) := by
    unfold P50 Q50
    rw [div_mul_div_comm,div_mul_div_comm,mul_one]
  rw [e,e,e] at g
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,Real.sq_sqrt (by norm_num),div_le_iff₀ (by norm_num)]
  linarith only [g,diag50 a b ha hb i,diag50 b c hb hc j,diag50 c a hc ha k,
    Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hc]

private theorem pair61 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (s : a+b+c=2) :
    a*c+b*√a*√c+|a-b| * |b-c| ≤ 2*√(a+b-2*a*b)*√(b+c-2*b*c) := by
  let u := √(c*(a+b))
  let v := √(a*(b+c))
  have hu : u^2=c*(a+b) := Real.sq_sqrt (by positivity)
  have hv : v^2=a*(b+c) := Real.sq_sqrt (by positivity)
  have l : 2*(a+b-2*a*b)=u^2+|a-b|^2 := by
    rw [hu,sq_abs]
    linarith only [congrArg (fun t => (a+b)*t) s]
  have m : 2*(b+c-2*b*c)=v^2+|b-c|^2 := by
    rw [hv,sq_abs]
    linarith only [congrArg (fun t => (b+c)*t) s]
  have t : a*c+b*√a*√c ≤ u*v := by
    apply le_of_sq_le_sq _ (by unfold u v; positivity)
    rw [mul_pow,hu,hv,add_sq,mul_pow,mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hc]
    have w := sq_nonneg (√a-√c)
    rw [sub_sq,Real.sq_sqrt ha,Real.sq_sqrt hc] at w
    linarith only [mul_nonneg (show 0 ≤ a*b*c by positivity) w]
  refine (add_le_add t (le_refl _)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (show 0 ≤ a+b-2*a*b by nlinarith [sq_nonneg |a-b|]),
    Real.sq_sqrt (show 0 ≤ b+c-2*b*c by nlinarith [sq_nonneg |b-c|])]
  linarith only [sq_nonneg (u* |b-c|-v* |a-b|),congrArg₂ (· * ·) l m]

private theorem ordered61 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (l : b ≤ a) (m : c ≤ b) :
    a*b+b*c+c*a ≤ b*√a*√c+c*√b*√a+a*√c*√b+|a-b| * |b-c|+|b-c| * |c-a|+|c-a| * |a-b| := by
  rw [abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonneg (sub_nonneg.mpr m),abs_sub_comm c a,
    abs_of_nonneg (sub_nonneg.mpr (m.trans l))]
  have t (x y z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
      y*(√x-√z)^2=y*x+y*z-2*y*√x*√z := by
    rw [sub_sq,Real.sq_sqrt hx,Real.sq_sqrt hz]
    ring
  have r : a*(√a-√c)^2 ≤ (a-c)^2 := by
    have u : a ≤ (√a+√c)^2 := by
      rw [add_sq,Real.sq_sqrt ha,Real.sq_sqrt hc]
      linarith only [hc,show 0 ≤ √a*√c by positivity]
    refine (mul_le_mul_of_nonneg_right u (sq_nonneg (√a-√c))).trans ?_
    rw [← mul_pow,← sq_sub_sq,Real.sq_sqrt ha,Real.sq_sqrt hc]
  have p := mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt l)) (sub_nonneg.mpr (Real.sqrt_le_sqrt m))
  linarith only [t a b c ha hc,t b c a hb ha,t c a b hc hb,r,mul_nonneg ha p,
    mul_le_mul_of_nonneg_right l (sq_nonneg (√a-√c)),mul_le_mul_of_nonneg_right (m.trans l) (sq_nonneg (√b-√a)),
    mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr m)]

-- p.154 | 第9章 第61题
theorem q61 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (s : a+b+c=2) :
    2 ≤ √(a+b-2*a*b)+√(b+c-2*b*c)+√(c+a-2*c*a) := by
  have aux (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (l : y ≤ x) (m : z ≤ y) :
      x*y+y*z+z*x ≤ y*√x*√z+z*√y*√x+x*√z*√y+|x-y| * |y-z|+|y-z| * |z-x|+|z-x| * |x-y| :=
    ordered61 x y z hx hy hz l m
  have key : a*b+b*c+c*a ≤ b*√a*√c+c*√b*√a+a*√c*√b+|a-b| * |b-c|+|b-c| * |c-a|+|c-a| * |a-b| := by
    rcases le_total a b with i|i <;> rcases le_total b c with j|j <;> rcases le_total c a with k|k
    all_goals first
      | linarith only [aux a b c ha hb hc i j]
      | linarith only [aux c a b hc ha hb k i]
      | linarith only [aux b c a hb hc ha j k]
      | have t := aux c b a hc hb ha j i
        rw [abs_sub_comm c b,abs_sub_comm b a,abs_sub_comm a c] at t
        linarith only [t]
      | have t := aux b a c hb ha hc i k
        rw [abs_sub_comm c b,abs_sub_comm b a,abs_sub_comm a c] at t
        linarith only [t]
      | have t := aux a c b ha hc hb k j
        rw [abs_sub_comm c b,abs_sub_comm b a,abs_sub_comm a c] at t
        linarith only [t]
  have nn (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (p : x+y+z=2) : 0 ≤ x+y-2*x*y := by
    linarith only [mul_nonneg hz (add_nonneg hx hy),sq_nonneg (x-y),congrArg (fun t => t*(x+y)) p]
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [s,key,pair61 a b c ha hb hc s,pair61 b c a hb hc ha (by linarith),
    pair61 c a b hc ha hb (by linarith),Real.sq_sqrt (nn a b c ha hb hc s),
    Real.sq_sqrt (nn b c a hb hc ha (by linarith)),Real.sq_sqrt (nn c a b hc ha hb (by linarith))]

noncomputable def K55 : ℝ := Real.log (9/8) / Real.log (3/2)

private theorem facts55 : (3/2:ℝ)^K55=9/8 ∧ 1/4 ≤ K55 ∧ K55 ≤ 1/3 := by
  have e : (3/2:ℝ)^K55=9/8 := by
    unfold K55
    rw [Real.rpow_def_of_pos (by norm_num),mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<3/2)).ne',
      Real.exp_log (by norm_num)]
  refine ⟨e,?_,?_⟩
  · by_contra p
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3/2) (show K55*4 ≤ 1 by linarith)
    rw [Real.rpow_one,Real.rpow_mul (by norm_num),e] at h
    norm_num at h
  · by_contra p
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3/2) (show 1 ≤ K55*3 by linarith)
    rw [Real.rpow_one,Real.rpow_mul (by norm_num),e] at h
    norm_num at h

private theorem lower55 (x t k : ℝ) (hx : 0 ≤ x) (ht : 0 < t) (hk : 0 < k) (h : k < 1) :
    t^k*x/(k*t+(1-k)*x) ≤ x^k := by
  have m := Real.geom_mean_le_arith_mean2_weighted hk.le (sub_nonneg.mpr h.le) ht.le hx
    (by linarith : k+(1-k)=1)
  have y : 0 < 1-k := by linarith
  rw [div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ x^k))
  rw [mul_left_comm (x^k),← Real.rpow_add' hx (by linarith),show k+(1-k)=1 by ring,Real.rpow_one]

private theorem pair55 (x y A B C : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 < A) (hb : 0 < B) (p : 2*C*B ≤ (A+B*((x+y)/2))*(A+B*(x+y))) :
    2*(C*((x+y)/2)/(A+B*((x+y)/2)))-(x-y)^2/4 ≤ C*x/(A+B*x)+C*y/(A+B*y) := by
  have w : 2*C*A*B ≤ (A+B*((x+y)/2))*((A+B*x)*(A+B*y)) := by
    linarith only [mul_le_mul_of_nonneg_left p ha.le,show 0 ≤ (A+B*((x+y)/2))*B^2*x*y by positivity]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left w (sq_nonneg (x-y))]

private theorem ordered55 (x y z k : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (s : x+y+z=3) (hz' : z ≤ 1) (l : 1/4 ≤ k) (r : k ≤ 1/3) (e : (3/2:ℝ)^k=9/8) :
    x*y+y*z+z*x ≤ x^k+y^k+z^k := by
  have hk : 0 < k := by linarith
  have hq : 0 < 1-k := by linarith
  have h (a : ℝ) (ha : 0 ≤ a) : a/(k+(1-k)*a) ≤ a^k := by
    simpa using lower55 a 1 k ha (by norm_num) hk (by linarith)
  have p : 1 ≤ k+(1-k)*((x+y)/2) := by nlinarith
  have v : (x+y)/2=(3-z)/2 := by linarith
  have w : ((3-z)/2)^2+(3-z)*z-(x-y)^2/4=x*y+y*z+z*x := by
    rw [show 3-z=x+y by linarith]
    ring
  rcases le_total (1/8) z with u|u
  · have m := pair55 x y k (1-k) 1 hx hy hk hq (by
      have t : 2*(1-k) ≤ k+(1-k)*(x+y) := by nlinarith
      linarith only [mul_le_mul p t (by positivity) (by positivity)])
    rw [v,one_mul,one_mul,one_mul] at m
    have f : ((3-z)/2)^2+(3-z)*z ≤ 2*((3-z)/2/(k+(1-k)*((3-z)/2)))+z/(k+(1-k)*z) := by
      have key : 0 ≤ k*(3*k-1)+(1-k)*z*(3-2*k-(1-k)*z) := by
        have a : -1/16 ≤ k*(3*k-1) := by nlinarith
        have b : 2/3 ≤ 1-k := by linarith
        have c : 1 ≤ 3-2*k-(1-k)*z := by nlinarith
        linarith only [a,mul_le_mul (mul_le_mul b u (by norm_num) (by positivity)) c (by norm_num) (by positivity)]
      have d : 0 ≤ 3-z := by linarith
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_nonneg key (sq_nonneg (z-1))]
    linarith only [h x hx,h y hy,h z hz,m,w,f]
  · have t : 9/4 ≤ k*(3/2)+(1-k)*(x+y) := by nlinarith
    have p' : 1 ≤ k*(3/2)+(1-k)*((x+y)/2) := by linarith
    have m := pair55 x y (k*(3/2)) (1-k) (9/8) hx hy (by positivity) hq
      (by linarith only [hk,mul_le_mul p' t (by norm_num) (by positivity)])
    rw [v] at m
    have g (a : ℝ) (ha : 0 ≤ a) := lower55 a (3/2) k ha (by norm_num) hk (by linarith)
    have gx := g x hx
    have gy := g y hy
    rw [e] at gx gy
    have f : 9/8-z/6 ≤ 9/8*((3-z)/2)/(k*(3/2)+(1-k)*((3-z)/2)) := by
      have d : 0 ≤ 3-z := by linarith
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_nonneg hz (show 0 ≤ 12-27*k-4*(1-k)*z by nlinarith)]
    have d : 2*z ≤ z/(k+(1-k)*z) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [mul_nonneg hz (show 0 ≤ 1-2*(k+(1-k)*z) by nlinarith)]
    linarith only [gx,gy,m,d,h z hz,f,w,hz,sq_nonneg z]

-- p.147 | 第9章 第55题
theorem q55 : IsLeast {k : ℝ | 0 < k ∧ ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a+b+c=3 →
    a*b+b*c+c*a ≤ a^k+b^k+c^k} K55 := by
  obtain ⟨e,l,r⟩ := facts55
  refine ⟨⟨by linarith,?_⟩,?_⟩
  · intro a b c ha hb hc s
    rcases le_total c 1 with i|i
    · exact ordered55 a b c K55 ha hb hc s i l r e
    rcases le_total b 1 with j|j
    · linarith only [ordered55 c a b K55 hc ha hb (by linarith) j l r e]
    linarith only [ordered55 b c a K55 hb hc ha (by linarith) (by linarith) l r e]
  · intro k h
    obtain ⟨hk,g⟩ := h
    have p := g (3/2) (3/2) 0 (by norm_num) (by norm_num) le_rfl (by norm_num)
    rw [Real.zero_rpow hk.ne'] at p
    by_contra n
    linarith only [p,e,Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<3/2) (lt_of_not_ge n)]

private noncomputable def F57 (x : ℝ) := (1-x)*(4*x+3)
private noncomputable def G57 (x : ℝ) := 1/((3-x)*(4*x+3))

private theorem cheb57 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (i : x ≤ 31/20) (j : y ≤ 31/20)
    (p : 1/4 ≤ x+y) (q : x+y ≤ 9/4) :
    0 ≤ (F57 x-F57 y)*(G57 x-G57 y) := by
  have e : F57 x-F57 y=(x-y)*(1-4*(x+y)) := by unfold F57; ring
  have f : G57 x-G57 y=(y-x)*(9-4*(x+y))/(((3-x)*(4*x+3))*((3-y)*(4*y+3))) := by
    have u : 0 < 3-x := by linarith
    have v : 0 < 3-y := by linarith
    unfold G57
    field_simp
    ring
  rw [e,f,← mul_div_assoc]
  have u : 0 < 3-x := by linarith
  have v : 0 < 3-y := by linarith
  apply div_nonneg _ (by positivity)
  linarith only [mul_nonneg (sq_nonneg (x-y)) (mul_nonneg (show 0 ≤ 4*(x+y)-1 by linarith)
    (show 0 ≤ 9-4*(x+y) by linarith))]

private theorem small57 (x y z t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (i : z ≤ 31/20)
    (j : t ≤ 31/20) (p : x+y ≤ 1/4) (q : z+t ≤ 9/4) :
    1/(3-x)+1/(3-y)+1/(3-z)+1/(3-t) ≤ 2 := by
  have f (a b : ℝ) (h : a ≤ b) (k : b < 3) : 1/(3-a) ≤ 1/(3-b) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have a := f x (1/4) (by linarith) (by norm_num)
  have b := f y (1/4) (by linarith) (by norm_num)
  rcases le_total z (9/8) with l|l
  · linarith only [a,b,f z (9/8) l (by norm_num),f t _ j (by norm_num)]
  linarith only [a,b,f t (9/8) (by linarith) (by norm_num),f z _ i (by norm_num)]

private theorem finish57 (x y z t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (i : x ≤ 31/20) (j : y ≤ 31/20) (k : z ≤ 31/20) (l : t ≤ 31/20)
    (a : x+y ≤ 9/4) (b : x+z ≤ 9/4) (c : x+t ≤ 9/4) (d : y+z ≤ 9/4)
    (e : y+t ≤ 9/4) (f : z+t ≤ 9/4) (s : 4*(x^2+y^2+z^2+t^2) ≤ 12+x+y+z+t) :
    1/(3-x)+1/(3-y)+1/(3-z)+1/(3-t) ≤ 2 := by
  rcases le_total (x+y) (1/4) with u|u
  · exact small57 x y z t hx hy k l u f
  rcases le_total (x+z) (1/4) with v|v
  · linarith only [small57 x z y t hx hz j l v e]
  rcases le_total (x+t) (1/4) with w|w
  · linarith only [small57 x t y z hx ht j k w d]
  rcases le_total (y+z) (1/4) with p|p
  · linarith only [small57 y z x t hy hz i l p c]
  rcases le_total (y+t) (1/4) with q|q
  · linarith only [small57 y t x z hy ht i k q b]
  rcases le_total (z+t) (1/4) with r|r
  · linarith only [small57 z t x y hz ht i j r a]
  have g (a : ℝ) (ha : 0 ≤ a) (h : a ≤ 31/20) : 0 ≤ G57 a := by
    have : 0 < 3-a := by linarith
    unfold G57; positivity
  have h (a : ℝ) (ha : 0 ≤ a) (h : a ≤ 31/20) : F57 a*G57 a=1-2*(1/(3-a)) := by
    have : 0 < 3-a := by linarith
    unfold F57 G57
    field_simp
    ring
  have key := mul_nonneg (show 0 ≤ F57 x+F57 y+F57 z+F57 t by unfold F57; linarith only [s])
    (add_nonneg (add_nonneg (add_nonneg (g x hx i) (g y hy j)) (g z hz k)) (g t ht l))
  linarith only [key,h x hx i,h y hy j,h z hz k,h t ht l,cheb57 x y hx hy i j u a,cheb57 x z hx hz i k v b,
    cheb57 x t hx ht i l w c,cheb57 y z hy hz j k p d,cheb57 y t hy ht j l q e,cheb57 z t hz ht k l r f]

private theorem moment57 (m n p q : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : m+n+p+q=4) (l : m ≤ 1) :
    n*p*q+m*p*q+m*n*q+m*n*p ≤ 3+m*n*p*q := by
  have r := amC n p q hn hp hq
  rw [show n+p+q=4-m by linarith] at r
  have u : 3*(n*p+p*q+q*n) ≤ (4-m)^2 := by
    rw [show 4-m=n+p+q by linarith]
    linarith only [sq_nonneg (n-p),sq_nonneg (p-q),sq_nonneg (q-n)]
  linarith only [mul_le_mul_of_nonneg_left r (sub_nonneg.mpr l),mul_le_mul_of_nonneg_left u hm,
    mul_nonneg (sq_nonneg (m-1)) (show 0 ≤ 17+2*m-m^2 by nlinarith)]

private theorem pair57 (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (s : a^2+b^2+c^2+d^2=4) : a*b*c+a*b*d ≤ 9/4 := by
  have u := amC (a^2) (b^2) (c^2+d^2) (by positivity) (by positivity) (by positivity)
  rw [show a^2+b^2+(c^2+d^2)=4 by linarith] at u
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [u,mul_nonneg (sq_nonneg (a*b)) (sq_nonneg (c-d))]

private theorem single57 (a b c d : ℝ) (s : a^2+b^2+c^2+d^2=4) : a*b*c ≤ 31/20 := by
  have u := amC (a^2) (b^2) (c^2) (by positivity) (by positivity) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [u,pow_le_pow_left₀ (show 0 ≤ a^2+b^2+c^2 by positivity) (show a^2+b^2+c^2 ≤ 4 by nlinarith) 3]

-- p.150 | 第9章 第57题
theorem q57 (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a^2+b^2+c^2+d^2=4) :
    1/(3-a*b*c)+1/(3-b*c*d)+1/(3-c*d*a)+1/(3-d*a*b) ≤ 2 := by
  have m : (a*b*c)^2+(b*c*d)^2+(c*d*a)^2+(d*a*b)^2 ≤ 3+(a*b*c*d)^2 := by
    rcases le_total (a^2) 1 with i|i
    · linarith only [moment57 _ _ _ _ (sq_nonneg a) (sq_nonneg b) (sq_nonneg c) (sq_nonneg d) h i]
    rcases le_total (b^2) 1 with j|j
    · linarith only [moment57 _ _ _ _ (sq_nonneg b) (sq_nonneg c) (sq_nonneg d) (sq_nonneg a) (by linarith) j]
    rcases le_total (c^2) 1 with k|k
    · linarith only [moment57 _ _ _ _ (sq_nonneg c) (sq_nonneg d) (sq_nonneg a) (sq_nonneg b) (by linarith) k]
    linarith only [moment57 _ _ _ _ (sq_nonneg d) (sq_nonneg a) (sq_nonneg b) (sq_nonneg c) (by linarith) (by linarith)]
  have p : a*b*c*d ≤ 1 := by
    linarith only [h,sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg (a*b-c*d),
      pow_le_pow_left₀ (show 0 ≤ a*b+c*d by positivity)
        (show a*b+c*d ≤ 2 by linarith only [h,sq_nonneg (a-b),sq_nonneg (c-d)]) 2]
  have u : 4*a*b*c*d ≤ a*b*c+b*c*d+c*d*a+d*a*b := by
    have f := fourC (a*b*c) (b*c*d) (c*d*a) (d*a*b) (by positivity) (by positivity) (by positivity) (by positivity)
    by_contra n
    linarith only [f,pow_lt_pow_left₀ (lt_of_not_ge n) (by positivity) (show 4 ≠ 0 by norm_num),
      mul_le_mul_of_nonneg_left p (show 0 ≤ (a*b*c*d)^3 by positivity)]
  refine finish57 _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)
    (single57 a b c d h) (single57 b c d a (by linarith)) (single57 c d a b (by linarith))
    (single57 d a b c (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linarith only [pair57 b c a d hb hc ha hd (by linarith)]
  · linarith only [pair57 a c b d ha hc hb hd (by linarith)]
  · linarith only [pair57 a b c d ha hb hc hd h]
  · linarith only [pair57 c d a b hc hd ha hb (by linarith)]
  · linarith only [pair57 b d a c hb hd ha hc (by linarith)]
  · linarith only [pair57 a d b c ha hd hb hc (by linarith)]
  · linarith only [m,u,mul_le_mul_of_nonneg_left p (show 0 ≤ a*b*c*d by positivity)]


end PartC2

#print axioms PartC2.q1
#print axioms PartC2.q45
#print axioms PartC2.q56
#print axioms PartC2.q59
#print axioms PartC2.q52
#print axioms PartC2.q48
#print axioms PartC2.q53
#print axioms PartC2.q58
#print axioms PartC2.q63
#print axioms PartC2.q2
#print axioms PartC2.q51
#print axioms PartC2.q42a
#print axioms PartC2.q42b
#print axioms PartC2.q46
#print axioms PartC2.q47
#print axioms PartC2.q43
#print axioms PartC2.q62
#print axioms PartC2.q49
#print axioms PartC2.q54
#print axioms PartC2.q60
#print axioms PartC2.q44
#print axioms PartC2.q50
#print axioms PartC2.q61
#print axioms PartC2.q55
#print axioms PartC2.q57
