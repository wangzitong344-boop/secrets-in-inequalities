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
namespace V2K

private theorem shift (G : ℝ → ℝ → ℝ → ℝ)
    (rot : ∀ a b c, G a b c = G b c a)
    (base : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ G (x+z) (y+z) z)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : 0 ≤ G a b c := by
  have aux (u v w : ℝ) (hw : 0≤w) (hu : w≤u) (hv : w≤v) : 0≤G u v w := by
    convert base (u-w) (v-w) w (sub_nonneg.mpr hu) (sub_nonneg.mpr hv) hw using 2 <;> ring
  rcases le_total c a with h | h
  · rcases le_total c b with j | j
    · exact aux a b c hc h j
    · rw [← rot c a b]
      exact aux c a b hb j (j.trans h)
  · rcases le_total a b with j | j
    · rw [rot]
      exact aux b c a ha j h
    rw [← rot c a b]
    exact aux c a b hb (j.trans h) j

private noncomputable def G (a b c : ℝ) :=
  4*(a+b+c)^2*max |a-b| (max |b-c| |c-a|) -
  ((2*a+2*b+5*c)*(a-b)^2+(2*b+2*c+5*a)*(b-c)^2+(2*c+2*a+5*b)*(c-a)^2)

theorem ex245 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (s : a+b+c=3) :
    a^2+b^2+c^2-8/3*max |a-b| (max |b-c| |c-a|) ≤ 1+2*a*b*c := by
  have rot (a b c : ℝ) : G a b c = G b c a := by
    unfold G
    rw [show max |a-b| (max |b-c| |c-a|)=max |b-c| (max |c-a| |a-b|)
      by simp [max_comm, max_assoc, max_left_comm]]
    ring
  have up (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
      0 ≤ G (x+y+z) (y+z) z := by
    unfold G
    rw [abs_of_nonneg (show 0≤x+y+z-(y+z) by linarith), abs_of_nonneg (show 0≤y+z-z by linarith),
      abs_of_nonpos (show z-(x+y+z)≤0 by linarith),max_eq_right (show y+z-z ≤ -(z-(x+y+z)) by linarith),max_eq_right (by linarith)]
    ring_nf
    positivity
  have base (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0≤ G (x+z) (y+z) z := by
    rcases le_total y x with u|u
    · convert up (x-y) y z (sub_nonneg.mpr u) hy hz using 2 <;> ring
    have sym (a b c : ℝ) : G a b c = G b a c := by
      unfold G
      rw [abs_sub_comm a b,abs_sub_comm b c,abs_sub_comm c a,max_comm |c-b| |a-c|]
      ring
    rw [sym]
    convert up (y-x) x z (sub_nonneg.mpr u) hx hz using 2 <;> ring
  have m := shift G rot base a b c ha hb hc
  unfold G at m
  rw [s] at m
  linarith only [m,congrArg (fun r : ℝ => r*((a-b)^2+(b-c)^2+(c-a)^2)) s,
    congrArg (fun r : ℝ => r*(a*b+b*c+c*a)) s,congrArg (fun r : ℝ => r^2) s]

private noncomputable def H (k a b c : ℝ) :=
  3*(a^4+b^4+c^4-a*b*c*(a+b+c))-k*(a-b)*(b-c)*(c-a)*(a+b+c)

theorem ex251 (k : ℝ) :
    (∀ a b c : ℝ, 0≤a → 0≤b → 0≤c → a+b+c=3 →
      k*(a-b)*(b-c)*(c-a) ≤ a^4+b^4+c^4-3*a*b*c) ↔
    -6*√2 ≤ k ∧ k ≤ 6*√2 := by
  have hs := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have hp := Real.sqrt_nonneg 2
  constructor
  · intro h
    let r := (√6+√2)/2
    have h6 := Real.sq_sqrt (show (0:ℝ)≤6 by norm_num)
    have h6p := Real.sqrt_nonneg 6
    have hr : 1 < r := by unfold r; nlinarith
    have hr2 : r^2-1=√2*r := by unfold r; linarith only [hs,h6]
    have ht : 0 < 1+r := by linarith
    let u := 3/(1+r)
    let v := u*r
    have hu : 0<u := by unfold u; positivity
    have hv : 0<v := mul_pos hu (by linarith)
    have hsum : u+v=3 := by unfold v u; field_simp; ring
    have hvu : u<v := by unfold v; nlinarith
    have he : v^2-u^2=√2*u*v := by unfold v; linear_combination u^2*hr2
    have hf : u^4+v^4 = 6*√2*(u*v*(v-u)) := by
      have h1 : (v^2-u^2)^2 = 2*u^2*v^2 := by rw [he,mul_pow,mul_pow,hs]
      have h2 : (v^2-u^2) = 3*(v-u) := by linear_combination (v-u)*hsum
      linarith only [h1,congrArg (fun w : ℝ => w*(v^2-u^2)) he,
        congrArg (fun w : ℝ => w*(√2*u*v)) h2]
    have k1 := h u v 0 hu.le hv.le le_rfl (by linarith)
    have k2 := h v u 0 hv.le hu.le le_rfl (by linarith)
    have hg := mul_pos (mul_pos hu hv) (sub_pos.mpr hvu)
    constructor <;> apply le_of_mul_le_mul_right _ hg <;> linarith only [k1,k2,hf]
  rintro ⟨hlo,hhi⟩ a b c ha hb hc hsum
  have h9 : 6*√2 ≤ 9 := by nlinarith
  have aux (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0≤ H k (x+z) (y+z) z := by
    have bd (r u v : ℝ) (hu : 0≤u) (hv : 0≤v) (huv : u≤v) (hr : r≤6*√2) :
        0 ≤ 3*(u^4+v^4)-r*u*v*(v^2-u^2) ∧
        0 ≤ 4*(u^3+v^3)-u*v*(u+v)-r*u*v*(v-u) := by
      have f := mul_nonneg (mul_nonneg hu hv) (sub_nonneg.mpr huv)
      have j := mul_nonneg f (add_nonneg hv hu)
      constructor
      · linarith only [sq_nonneg (v^2-u^2-√2*u*v),
          congrArg (fun w : ℝ => w*(u^2*v^2)) hs, mul_le_mul_of_nonneg_right hr j]
      linarith only [pow_nonneg hu 3, mul_nonneg hv (sq_nonneg (4*v-5*u)),
        mul_nonneg hv (sq_nonneg u),mul_le_mul_of_nonneg_right (hr.trans h9) f]
    have w : 0 ≤ (x^2+y^2-x*y)*z^2 :=
      mul_nonneg (by nlinarith [sq_nonneg (x-y)]) (sq_nonneg z)
    unfold H
    rcases le_total x y with l|l
    · obtain ⟨i,j⟩ := bd k x y hx hy l hhi
      linarith only [i, mul_nonneg j hz, w]
    obtain ⟨i,j⟩ := bd (-k) y x hy hx l (by linarith)
    linarith only [i, mul_nonneg j hz, w]
  have t := shift (H k) (by intros; unfold H; ring) aux a b c ha hb hc
  unfold H at t
  rw [hsum] at t
  linarith only [t]
end V2K

#print axioms V2K.ex245
#print axioms V2K.ex251
