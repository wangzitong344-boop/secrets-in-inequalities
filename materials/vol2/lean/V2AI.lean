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
namespace V2AI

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

private noncomputable def r := √2
private noncomputable def h := √(5+4*r)
private noncomputable def C := (2*r-1)*h
noncomputable def K := 1-2/(C+1)
private noncomputable def A (a b c : ℝ) := a^2*c+b^2*a+c^2*b-3*a*b*c
private noncomputable def D (a b c : ℝ) := (a-b)^2+(b-c)^2+(c-a)^2
private noncomputable def M (a b c : ℝ) := min (b+c-a) (min (a+c-b) (a+b-c))
private noncomputable def G (a b c : ℝ) :=
  (C+1)*A a b c-(C-1)*A b a c-M a b c*D a b c
private theorem hr : r^2=2 := Real.sq_sqrt (by norm_num)
private theorem hh : h^2=5+4*r := Real.sq_sqrt (by unfold r; positivity)
private theorem hc : 0<C := by
  have rr : 0≤r := by unfold r; positivity
  have p : 0<2*r-1 := by nlinarith only [hr,rr]
  unfold C h
  positivity
private theorem rot (a b c : ℝ) : G a b c = G b c a := by
  have m : M a b c=M b c a := by
    unfold M
    rw [show a+c=c+a by ring,show b+a=a+b by ring]
    simp only [min_assoc,min_left_comm,min_comm]
  unfold G
  rw [m]
  unfold A D
  ring
private theorem base (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) :
    0≤G (x+y+z) (y+z) z := by
  have m : M (x+y+z) (y+z) z=z-x := by
    unfold M
    rw [min_eq_left (le_min (by linarith) (by linarith))]
    ring
  have hr' : 0≤3-2*r := by nlinarith only [hr]
  have hh' : 0≤h := by unfold h; positivity
  have eq : G (x+y+z) (y+z) z =
      2*(x+(1-h)/2*y)^2*(x+(1+(3-2*r)*h)/2*y) := by
    unfold G
    rw [m]
    unfold A C D
    linear_combination (-y^2*(-2*h*r*y+3*h*y+8*r*x+4*r*y-10*x-5*y)/4)*hh
      +(-2*y^2*(-h*y+4*x+2*y))*hr
  rw [eq]
  positivity
private theorem flip (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) :
    0≤G (y+z) (x+y+z) z := by
  have i : M (y+z) (x+y+z) z=M (x+y+z) (y+z) z := by
    unfold M
    rw [show y+z+(x+y+z)=x+y+z+(y+z) by ring]
    simp only [min_assoc,min_left_comm,min_comm]
  have k := base x y z hx hy
  unfold G at k ⊢
  rw [i]
  unfold A D at k ⊢
  have l : 0≤2*C*x*y*(x+y) := by have h0 := hc; positivity
  linarith only [k,l]
theorem q25 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hab : c<a+b)
    (hbc : a<b+c) (hca : b<c+a) :
    K*(b/a+c/b+a/c-3) ≤ a/b+b/c+c/a-3 ∧
    (K*(b/a+c/b+a/c-3)=a/b+b/c+c/a-3 ↔ a=b ∧ b=c) := by
  have m : 0<M a b c := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have j := cyclicGap G rot (by intro x y z hx hy hz; exact base x y z hx hy)
      (by intro x y z hx hy hz; exact flip x y z hx hy) a b c ha.le hb.le hc.le
  have d : 0≤D a b c := by unfold D; positivity
  have p := V2AI.hc
  have e : ((a/b+b/c+c/a-3)-K*(b/a+c/b+a/c-3))*((C+1)*a*b*c)=G a b c+M a b c*D a b c := by
    unfold K G A
    field_simp
    ring
  have w : 0<(C+1)*a*b*c := by positivity
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ w
    rw [e]
    exact add_nonneg j (mul_nonneg m.le d)
  constructor
  · intro f
    rw [f,sub_self,zero_mul] at e
    have t : D a b c≤0 := le_of_mul_le_mul_left (by linarith only [j,e] : M a b c*D a b c≤M a b c*0) m
    unfold D at t
    constructor <;> nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  rintro ⟨rfl,rfl⟩
  rw [div_self ha.ne']
  ring
end V2AI

#print axioms V2AI.q25
