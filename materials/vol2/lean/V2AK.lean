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
namespace V2AK
private noncomputable def H (p x : ℝ) := p^2*x^3+(2*p-p^2-p^3)*x^2+(1+p-2*p^2)*x-p
private noncomputable def f (p x : ℝ) := x/(p*x^2+1)+(p+x^2)/(p*x)
private theorem bound (p a b : ℝ) (hp : 1≤p) (ha : 0<a) (hb : 0<b) (h : H p (b^2)=0) :
    f p b≤f p a := by
  have h0 : 0<p := by linarith
  have h1 : 0≤p-1 := by linarith
  let d := a^2*b^4*p^3+a^2*b^4*p^2+2*a^2*b^2*p*(p-1)+a^2*p+
    p*(a*b-b^2)^2+b^4*p*(p-1)+2*b^2*p+1
  have hd : 0≤d := by unfold d; positivity
  have e : f p a-f p b =
      (a-b)^2*d/(a*b^2*(a^2*p+1)*(b^2*p+1)^2)+
      (a-b)*H p (b^2)/(b^2*p*(b^2*p+1)^2) := by
    unfold f d H
    field_simp
    ring
  apply sub_nonneg.mp
  rw [e,h,mul_zero,zero_div,add_zero]
  positivity
private noncomputable def D (x r d : ℝ) := r^3-x^3+3*d*x
private theorem mono (x r y s d : ℝ) (hr : 0≤r) (hs : 0≤s) (_hd : 0≤d)
    (hx : r≤x) (hy : s≤y) (h : y≤x) (i : s≤r)
    (e : x^2-r^2=d) (g : y^2-s^2=d) :
    D y s d ≤ D x r d ∧ (x-r)^3≤(y-s)^3 := by
  have id (x r : ℝ) (l : x^2-r^2=d) : 4*D x r d=3*d*(x+r)+6*d*(x-r)-(x-r)^3 := by
    unfold D
    rw [← l]
    ring
  have k : (y-s-(x-r))*(x+r)=(y-s)*(x+r-(y+s)) := by linarith only [e,g]
  have u : 0≤x+r-(y+s) := by linarith
  have v : x-r≤y-s := by
    rcases (show 0≤x+r by linarith).eq_or_lt with j|j
    · linarith
    apply le_of_mul_le_mul_right _ j
    linarith only [k,mul_nonneg (sub_nonneg.mpr hy) u]
  refine ⟨?_,pow_le_pow_left₀ (sub_nonneg.mpr hx) v 3⟩
  have eq : 4*(D x r d-D y s d) =
      (y-s-(x-r))*(3*((x+r)-(y-s))*((y+s)-(x-r))+((x-r)-(y-s))^2) := by
    have a : (y-s-(x-r))*(x+r)*(y+s)=d*(x+r-(y+s)) := by
      rw [k,←g]
      ring
    have b : (x-r)*(x+r)+(y-s)*(y+s)=2*d := by linarith only [e,g]
    rw [mul_sub,id x r e,id y s g]
    linear_combination -3*a+3*(y-s-(x-r))*b
  have p : 0≤y-s-(x-r) := by linarith
  have q : 0≤x+r-(y-s) := by linarith
  have j : 0≤y+s-(x-r) := by linarith
  have m : 0≤4*(D x r d-D y s d) := by rw [eq]; positivity
  linarith
private noncomputable def A (p a b c : ℝ) :=
  (p*a+b)*(p*b+c)+(p*b+c)*(p*c+a)+(p*c+a)*(p*a+b)
private noncomputable def P (p a b c : ℝ) := (p*a+b)*(p*b+c)*(p*c+a)
private noncomputable def Q (a b c : ℝ) := a*b+b*c+c*a
private theorem edge (p k a b t : ℝ) (hp : 1≤p) (ha : 0≤a) (hb : 0≤b)
    (ht : 0<t) (h : H p (t^2)=0) (hk : k≤f p t) :
    k*P p a b 0≤A p a b 0 * √(a*b) := by
  have h0 : 0<p := by linarith
  rcases ha.eq_or_lt with i|i
  · rw [←i]; simp [A,P]
  rcases hb.eq_or_lt with j|j
  · rw [←j]; simp [A,P]
  let w := √(a*b)
  have hw : 0<w := by unfold w; positivity
  have e : w^2=a*b := sq_sqrt (by positivity)
  have m := hk.trans (bound p (a/w) t hp (by positivity) ht h)
  have E : f p (a/w)*P p a b 0=A p a b 0*w := by
    have g : b=w^2/a := by rw [eq_div_iff i.ne']; linarith only [e]
    unfold f P A
    rw [g]
    field_simp
    ring
  rw [← show w=√(a*b) from rfl,← E]
  apply mul_le_mul_of_nonneg_right m
  unfold P
  positivity
private theorem gap (p a b c : ℝ) (hp : 1≤p) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    9*(P p (a+c) (b+c) c-P p a b 0) ≤
    (p+1)*(A p (a+c) (b+c) c*√(3*Q (a+c) (b+c) c) - A p a b 0*√(3*(a*b))) := by
  let x := a+b+3*c
  let y := a+b
  let d := (a+b)^2-3*a*b
  let r := √(3*Q (a+c) (b+c) c)
  let s := √(3*(a*b))
  have hr : 0≤r := by unfold r; positivity
  have hs : 0≤s := by unfold s; positivity
  have er : r^2=3*Q (a+c) (b+c) c := sq_sqrt (by unfold Q; positivity)
  have es : s^2=3*(a*b) := sq_sqrt (by positivity)
  have hd : 0≤d := by unfold d; nlinarith [sq_nonneg (a-b),mul_nonneg ha hb]
  have hy : 0≤y := by unfold y; positivity
  have h : y≤x := by unfold x y; linarith
  have e : x^2-r^2=d := by rw [er]; unfold x d Q; ring
  have g : y^2-s^2=d := by rw [es]; unfold y d; ring
  have hx : r≤x := by nlinarith
  have ht : s≤y := by nlinarith
  have i : s≤r := by nlinarith [sq_le_sq₀ hy (hy.trans h) |>.mpr h]
  obtain ⟨u,v⟩ := mono x r y s d hr hs hd hx ht h i e g
  have hp0 : 0<p := by linarith
  have m := mul_le_mul_of_nonneg_left u (mul_nonneg (by positivity : 0≤p+1) (sq_nonneg (p-1)))
  have n := mul_le_mul_of_nonneg_left v (by positivity : 0≤(p+1)*p)
  change _ ≤ (p+1)*(A _ _ _ _*r-A _ _ _ _*s)
  unfold D x y d at m
  unfold x y at n
  unfold Q at er
  unfold A P
  linear_combination m/3+n/3+((p+1)*((p^2-p+1)*r-3*p*(a+b+3*c))/3)*er
    -((p+1)*((p^2-p+1)*s-3*p*(a+b))/3)*es
private theorem low (p k a b c t : ℝ) (hp : 1≤p) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (ht : 0<t) (h : H p (t^2)=0) (hk : k≤f p t) (hk' : k≤3*√3/(p+1)) :
    k*P p (a+c) (b+c) c ≤ A p (a+c) (b+c) c * √(Q (a+c) (b+c) c) := by
  have h0 : 0<p := by linarith
  have m := edge p k a b t hp ha hb ht h hk
  have n := gap p a b c hp ha hb hc
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤3), Real.sqrt_mul (by norm_num : (0:ℝ)≤3)] at n
  have diff : 0≤P p (a+c) (b+c) c-P p a b 0 := by unfold P; ring_nf; positivity
  have r3 : 0<√3 := by positivity
  have e := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have z := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hk') (mul_nonneg diff r3.le)
  apply le_of_mul_le_mul_right _ (show 0<(p+1)*√3 by positivity)
  linarith only [z,n,mul_le_mul_of_nonneg_right m (show 0≤(p+1)*√3 by positivity),
    congrArg (fun r : ℝ => r*(P p (a+c) (b+c) c-P p a b 0)) e]
theorem ex2511 (p a b c x : ℝ) (hp : 1≤p) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hx : 0<x) (h : p^2*x^3+(2*p-p^2-p^3)*x^2+(1+p-2*p^2)*x-p=0) (hq : a*b+b*c+c*a=1) :
    min (3*√3/(p+1)) (√x/(p*x+1)+(p+x)/(p*√x)) ≤ 1/(p*a+b)+1/(p*b+c)+1/(p*c+a) := by
  let k := min (3*√3/(p+1)) (√x/(p*x+1)+(p+x)/(p*√x))
  have h0 : 0<p := by linarith
  have ht : H p ((√x)^2)=0 := by rw [sq_sqrt hx.le]; exact h
  have hk : k≤f p (√x) := by unfold f; rw [sq_sqrt hx.le]; exact min_le_right _ _
  have hk' : k≤3*√3/(p+1) := min_le_left _ _
  have aux (u v w : ℝ) (hw : 0≤w) (hu : w≤u) (hv : w≤v) (q : u*v+v*w+w*u=1) :
      k*P p u v w≤A p u v w := by
    have l := low p k (u-w) (v-w) w (√x) hp (sub_nonneg.mpr hu) (sub_nonneg.mpr hv) hw
      (by positivity) ht hk hk'
    unfold Q at l
    rw [sub_add_cancel,sub_add_cancel,q,sqrt_one,mul_one] at l
    exact l
  have j : k*P p a b c≤A p a b c := by
    rcases le_total c a with i|i
    · rcases le_total c b with w|w
      · exact aux _ _ _ hc i w hq
      convert aux c a b hb w (w.trans i) (by linarith only [hq]) using 1 <;> simp only [A,P] <;> ring
    rcases le_total a b with w|w
    · convert aux b c a ha w i (by linarith only [hq]) using 1 <;> simp only [A,P] <;> ring
    convert aux c a b hb (w.trans i) w (by linarith only [hq]) using 1 <;> simp only [A,P] <;> ring
  have pair (u v w : ℝ) (hu : 0≤u) (hv : 0≤v) (q : u*v+v*w+w*u=1) : 0<p*u+v := by
    rcases hu.eq_or_lt with i|i
    · rw [←i] at q ⊢
      rcases hv.eq_or_lt with l|l
      · rw [←l] at q; linarith
      positivity
    positivity
  have h1 := pair a b c ha hb hq
  have h2 := pair b c a hb hc (by linarith only [hq])
  have h3 := pair c a b hc ha (by linarith only [hq])
  change k≤_
  unfold P A at j
  field_simp
  try rw [le_div_iff₀ (by positivity)]
  linarith only [j]
end V2AK

#print axioms V2AK.ex2511
