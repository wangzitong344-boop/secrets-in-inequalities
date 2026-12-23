import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
set_option maxHeartbeats 14000000
namespace Extra90
open Real
noncomputable def P (k a b c d : ℝ) := (k+a^2)*(k+b^2)*(k+c^2)*(k+d^2)
noncomputable def A (k : ℝ) := (2-√(4-3*k))/3
noncomputable def B (k : ℝ) := if k≤4/3 then min ((k+1)^4) (P k (A k) (A k) (A k) (4-3*A k)) else (k+1)^4
private theorem basic (k : ℝ) : B k ≤ (k+1)^4 := by unfold B; split; exact min_le_left _ _; exact le_rfl
private theorem triple (k x y : ℝ) (hk : 1≤k) (e : 3*x+y=4) (p : x*y=k) :
    B k ≤ P k x x x y := by
  have h : k=x*(4-3*x) := by rw [← p,show 4-3*x=y by linarith]
  rcases le_total x (2/3) with g|g
  · have k4 : k≤4/3 := by nlinarith [sq_nonneg (3*x-2)]
    have ax : A k=x := by
      unfold A
      rw [show 4-3*k=(2-3*x)^2 by linarith,Real.sqrt_sq (by linarith)]
      ring
    unfold B
    rw [if_pos k4,ax,show 4-3*x=y by linarith]
    exact min_le_right _ _
  have x1 : x≤1 := by nlinarith [sq_nonneg (x-1)]
  have u : 0≤1-x := by linarith
  have v : 0≤3*x-2 := by linarith
  refine (basic k).trans ?_
  rw [h,show y=4-3*x by linarith]
  unfold P
  apply sub_nonneg.mp
  convert (show 0≤(1-x)^3*(2127*(1-x)^5+5672*(1-x)^4*(3*x-2)+5312*(1-x)^3*(3*x-2)^2+
    2256*(1-x)^2*(3*x-2)^3+440*(1-x)*(3*x-2)^4+32*(3*x-2)^5) by positivity) using 1
  ring

private theorem pair (k a b c d : ℝ) (hk : 1≤k) (ha : 0≤a) (hb : 0≤b)
    (h : ∀ u v : ℝ, 0≤u → 0≤v → u+v=a+b → P k a b c d ≤ P k u v c d) :
    a=b ∨ a*b=k := by
  have kp : 0<k := by linarith
  have cmp (u v : ℝ) (hu : 0≤u) (hv : 0≤v) (e : u+v=a+b) : (a*b-k)^2 ≤ (u*v-k)^2 := by
    have j := h u v hu hv e
    unfold P at j
    have j := le_of_mul_le_mul_right (le_of_mul_le_mul_right j (by positivity : 0<k+d^2)) (by positivity : 0<k+c^2)
    linarith only [j,congrArg (fun x => k*x^2) e]
  let m := (a+b)/2
  have hm : 0≤m := by unfold m; positivity
  have l : a*b ≤ m^2 := by unfold m; nlinarith [sq_nonneg (a-b)]
  rcases le_total (m^2) k with g|g
  · left
    have j := cmp m m hm hm (by unfold m; ring)
    have s : a*b=m^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr l),sq_nonneg (m^2-a*b)]
    unfold m at s
    nlinarith [sq_nonneg (a-b)]
  right
  let t := √(m^2-k)
  have p : 0≤t := sqrt_nonneg _
  have s : t^2=m^2-k := sq_sqrt (sub_nonneg.mpr g)
  have j := cmp (m-t) (m+t) (by nlinarith) (by positivity) (by unfold m; ring)
  rw [show (m-t)*(m+t)=k by linarith] at j
  nlinarith [sq_nonneg (a*b-k)]

private theorem reduce (k a b c d : ℝ) (hk : 1≤k) (e : a+b+c+d=4)
    (ab : a=b ∨ a*b=k) (ac : a=c ∨ a*c=k) (ad : a=d ∨ a*d=k) :
    B k ≤ P k a b c d := by
  have kp : 0<k := by linarith
  have dup (x y : ℝ) (h : 2*x+2*y=4) (l : x*y=k) : B k ≤ P k x x y y := by
    have f : x=y := by nlinarith [sq_nonneg (x-y),congrArg (fun z : ℝ => z^2) h]
    have g : x=1 := by linarith
    rw [← f,g]
    convert basic k using 1
    unfold P; ring
  have equ (x y : ℝ) (p : a*x=k) (q : a*y=k) : x=y := by
    apply mul_left_cancel₀ (show a≠0 by intro h; rw [h,zero_mul] at p; linarith)
    rw [p,q]
  rcases ab with ab|ab <;> rcases ac with ac|ac <;> rcases ad with ad|ad
  · have f : a=1 := by linarith
    rw [← ab,← ac,← ad,f]
    convert basic k using 1
    unfold P; ring
  · rw [← ab,← ac]; exact triple k a d hk (by linarith) ad
  · rw [← ab,← ad]; convert triple k a c hk (by linarith) ac using 1; unfold P; ring
  · have f := equ _ _ ac ad
    rw [← ab,← f]; exact dup a c (by linarith) ac
  · rw [← ac,← ad]; convert triple k a b hk (by linarith) ab using 1; unfold P; ring
  · have f := equ _ _ ab ad
    rw [← ac,← f]; convert dup a b (by linarith) ab using 1; unfold P; ring
  · have f := equ _ _ ab ac
    rw [← ad,← f]; convert dup a b (by linarith) ab using 1; unfold P; ring
  · have f := equ _ _ ab ac
    have g := equ _ _ ab ad
    rw [← f,← g]; convert triple k b a hk (by linarith) (by linarith) using 1; unfold P; ring


theorem general (k a b c d : ℝ) (hk : 1≤k) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (e : a+b+c+d=4) : B k ≤ P k a b c d := by
  let D : Set (ℝ × ℝ × ℝ × ℝ) := Set.Icc (0,0,0,0) (4,4,4,4) ∩
    {x | x.1+x.2.1+x.2.2.1+x.2.2.2=4}
  let F := fun x : ℝ × ℝ × ℝ × ℝ => P k x.1 x.2.1 x.2.2.1 x.2.2.2
  have comp : IsCompact D := isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have mem (u v w z : ℝ) (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) (hz : 0≤z) (s : u+v+w+z=4) :
      (u,v,w,z)∈D :=
    ⟨⟨⟨hu,hv,hw,hz⟩,⟨by change u≤4; linarith,by change v≤4; linarith,
      by change w≤4; linarith,by change z≤4; linarith⟩⟩,s⟩
  have m := mem a b c d ha hb hc hd e
  obtain ⟨⟨x,y,z,w⟩,h,hmin⟩ := comp.exists_isMinOn ⟨_,m⟩
    (show ContinuousOn F D by unfold F P; fun_prop)
  refine le_trans ?_ (hmin m)
  have hx : 0≤x := h.1.1.1
  have hy : 0≤y := h.1.1.2.1
  have hz : 0≤z := h.1.1.2.2.1
  have hw : 0≤w := h.1.1.2.2.2
  have j : x+y+z+w=4 := h.2
  apply reduce k x y z w hk j
  · apply pair k x y z w hk hx hy
    intro u v hu hv s
    exact hmin (mem u v z w hu hv hz hw (by linarith))
  · apply pair k x z y w hk hx hz
    intro u v hu hv s
    have l := hmin (mem u v y w hu hv hy hw (by linarith))
    change P k x y z w ≤ P k u v y w at l
    convert l using 1
    unfold P; ring
  · apply pair k x w y z hk hx hw
    intro u v hu hv s
    have l := hmin (mem u v y z hu hv hy hz (by linarith))
    change P k x y z w ≤ P k u v y z at l
    convert l using 1
    unfold P; ring

theorem special (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (e : a+b+c+d=4) : 6480≤(5+4*a^2)*(5+4*b^2)*(5+4*c^2)*(5+4*d^2) ∧
      10^4/9^3≤(1+a^2)*(1+b^2)*(1+c^2)*(1+d^2) ∧
      2401≤(4+3*a^2)*(4+3*b^2)*(4+3*c^2)*(4+3*d^2) := by
  have l := general (5/4) a b c d (by norm_num) ha hb hc hd e
  have r := general 1 a b c d (by norm_num) ha hb hc hd e
  have t := general (4/3) a b c d (by norm_num) ha hb hc hd e
  have j : √((1:ℝ)/4)=1/2 := by rw [Real.sqrt_div (by norm_num),Real.sqrt_one,show √(4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  norm_num [B,A,P,j,min_def] at l r t
  exact ⟨by linarith only [l],by linarith only [r],by linarith only [t]⟩
end Extra90

#print axioms Extra90.general
#print axioms Extra90.special
