import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 3000000
namespace PartB
theorem ex601 (x y z : ℝ) (h : x*y+y*z+z*x=1) : 4 ≤ 10*x^2+10*y^2+z^2 := by
  linarith [sq_nonneg (x-y),sq_nonneg (4*x-z),sq_nonneg (4*y-z)]

theorem ex611 (k : ℝ) (hk : 0 < k) :
    let r := (-1+√(1+8*k))/2
    (∀ x y z : ℝ, x*y+y*z+z*x=1 → r ≤ k*(x^2+y^2)+z^2) ∧
    ∃ x y z : ℝ, 0<x ∧ 0<y ∧ 0<z ∧ x*y+y*z+z*x=1 ∧ r=k*(x^2+y^2)+z^2 := by
  intro r
  have hr : 0 < r := by
    unfold r
    nlinarith [sq_sqrt (show 0 ≤ 1+8*k by positivity),sqrt_nonneg (1+8*k)]
  have e : r^2+r=2*k := by unfold r; linarith [sq_sqrt (show 0 ≤ 1+8*k by positivity)]
  constructor
  · intro x y z h
    linarith only [congrArg (fun u : ℝ => u*(x^2+y^2)) e,congrArg (fun u : ℝ => r*u) h,
      mul_nonneg hr.le (sq_nonneg (x-y)),sq_nonneg (r*x-z),sq_nonneg (r*y-z)]
  · let u := √(1+2*r)
    have hu : 0<u := by unfold u; positivity
    have eu : u^2=1+2*r := sq_sqrt (by positivity)
    refine ⟨1/u,1/u,r/u,by positivity,by positivity,by positivity,?_,?_⟩
    · field_simp; linarith
    · field_simp; rw [eu]; linarith

theorem ex612 (r : ℝ) (hr : 0<r) (e : r^2=2) :
    (∀ x y z t : ℝ, x*y+y*z+z*t+t*x=1 → 2*r ≤ 5*x^2+4*y^2+5*z^2+t^2) ∧
    ∃ x y z t : ℝ, x*y+y*z+z*t+t*x=1 ∧ 2*r=5*x^2+4*y^2+5*z^2+t^2 := by
  constructor
  · intro x y z t h
    linarith only [sq_nonneg (x-r*y),sq_nonneg (z-r*y),sq_nonneg (2*r*x-t),
      sq_nonneg (2*r*z-t),congrArg (fun u : ℝ => u*(2*y^2+2*x^2+2*z^2)) e,
      congrArg (fun u : ℝ => r*u) h]
  · let u := √(10*r)
    have hu : 0<u := by unfold u; positivity
    have eu : u^2=10*r := sq_sqrt (by positivity)
    refine ⟨r/u,1/u,r/u,4/u,?_,?_⟩
    · field_simp; linarith
    · field_simp; rw [eu]; linarith

theorem ex613 :
    let b := (-1+√37)/6
    let a := (3-b)/2
    0<a ∧ 0<b ∧ a+a+b=3 ∧ a^2+a^2+b^3=6*a-2*(a^2+b^3) ∧
    ∀ x y z : ℝ, 0<z → x+y+z=3 → 6*a-2*(a^2+b^3) ≤ x^2+y^2+z^3 := by
  intro b a
  have t := sq_sqrt (show (0:ℝ) ≤ 37 by norm_num)
  have hb : 0 < b := by unfold b; nlinarith [sqrt_nonneg 37]
  have ha : 0 < a := by unfold a b; nlinarith
  have e : 3*b^2=2*a := by unfold a b; linarith
  have s : a+a+b=3 := by unfold a; ring
  refine ⟨ha,hb,s,?_,?_⟩
  · linear_combination b*e + 2*a*s
  · intro x y z hz h
    linarith only [sq_nonneg (x-a),sq_nonneg (y-a),mul_nonneg (sq_nonneg (z-b))
      (show 0 ≤ z+2*b by positivity), congrArg (fun u : ℝ => u*z) e,
      congrArg (fun u : ℝ => 2*a*u) h]


private theorem balTerm (a d R x X u : ℝ) (ha : 0<a) (hd : 0<d) (_hr : 0<R)
    (hx : 0<x) (hX : 0<X) (hu : 0<u) (e : (d+a)*X=R) :
    R*log (x/X) - a*X*log u ≤ d*(x-X)+a*(x/u-X) := by
  have l := log_le_sub_one_of_pos (div_pos hx hX)
  have m := log_le_sub_one_of_pos (div_pos (div_pos hx hX) hu)
  rw [log_div (div_pos hx hX).ne' hu.ne'] at m
  have f := mul_le_mul_of_nonneg_left l (show 0≤d*X by positivity)
  have g := mul_le_mul_of_nonneg_left m (show 0≤a*X by positivity)
  rw [show d*X*(x/X-1)=d*(x-X) by field_simp; ring] at f
  rw [show a*X*(x/X/u-1)=a*(x/u-X) by field_simp; ring] at g
  linarith only [f,g,congrArg (fun t : ℝ => t*log (x/X)) e]

private theorem bal (a b c d R X Y Z : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hd : 0<d) (hr : 0<R) (hX : 0<X) (hY : 0<Y) (hZ : 0<Z)
    (ea : (d+a)*X=R) (eb : (d+b)*Y=R) (ec : (d+c)*Z=R)
    (sum : a*X+b*Y+c*Z=R) (prod : X*Y*Z=R)
    (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) (h : a*x+b*y+c*z ≤ x*y*z) :
    X+Y+Z ≤ x+y+z := by
  let u := (a*x+b*y+c*z)/R
  have hu : 0<u := by unfold u; positivity
  have q : u ≤ x/X*(y/Y)*(z/Z) := by
    rw [div_mul_div_comm,div_mul_div_comm,prod]
    exact div_le_div_of_nonneg_right h hr.le
  have l := log_le_log hu q
  rw [log_mul (mul_pos (div_pos hx hX) (div_pos hy hY)).ne' (div_pos hz hZ).ne',
    log_mul (div_pos hx hX).ne' (div_pos hy hY).ne'] at l
  have f : a*(x/u)+b*(y/u)+c*(z/u)=R := by
    rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
    unfold u
    field_simp
  apply le_of_mul_le_mul_left _ hd
  linarith only [f,sum,balTerm a d R x X u ha hd hr hx hX hu ea,
    balTerm b d R y Y u hb hd hr hy hY hu eb,balTerm c d R z Z u hc hd hr hz hZ hu ec,
    mul_le_mul_of_nonneg_left l hr.le,congrArg (fun t : ℝ => t*log u) sum]

theorem ex614 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : 2/d=1/(d+a)+1/(d+b)+1/(d+c)) :
    let M := 2/d*√((d+a)*(d+b)*(d+c))
    (∀ x y z : ℝ, 0<x → 0<y → 0<z → a*x+b*y+c*z=x*y*z → M≤x+y+z) ∧
    ∃ x y z : ℝ, 0<x ∧ 0<y ∧ 0<z ∧ a*x+b*y+c*z=x*y*z ∧ M=x+y+z := by
  let R := √((d+a)*(d+b)*(d+c))
  have hr : 0<R := by unfold R; positivity
  have er : R^2=(d+a)*(d+b)*(d+c) := sq_sqrt (by positivity)
  let X := R/(d+a)
  let Y := R/(d+b)
  let Z := R/(d+c)
  have hx : 0<X := by unfold X; positivity
  have hy : 0<Y := by unfold Y; positivity
  have hz : 0<Z := by unfold Z; positivity
  have ea : (d+a)*X=R := by unfold X; field_simp
  have eb : (d+b)*Y=R := by unfold Y; field_simp
  have ec : (d+c)*Z=R := by unfold Z; field_simp
  have ep : X*Y*Z=R := by
    unfold X Y Z
    rw [div_mul_div_comm,div_mul_div_comm,← er]
    field_simp; ring
  have es : 2/d*R=X+Y+Z := by unfold X Y Z; rw [h]; ring
  have s : a*X+b*Y+c*Z=R := by
    have q := congrArg (fun t : ℝ => d*t) es
    dsimp only at q
    rw [show d*(2/d*R)=2*R by field_simp] at q
    linarith only [ea,eb,ec,q]
  change (∀ x y z : ℝ, 0<x → 0<y → 0<z → a*x+b*y+c*z=x*y*z → 2/d*R≤x+y+z) ∧
    ∃ x y z : ℝ, 0<x ∧ 0<y ∧ 0<z ∧ a*x+b*y+c*z=x*y*z ∧ 2/d*R=x+y+z
  rw [es]
  refine ⟨?_, X,Y,Z,hx,hy,hz,s.trans ep.symm,rfl⟩
  intro x y z p q r e
  exact bal a b c d R X Y Z ha hb hc hd hr hx hy hz ea eb ec s ep x y z p q r e.le

theorem ex725 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : 21*a*b+2*b*c+8*c*a≤12) : 15/2 ≤ 1/a+2/b+3/c := by
  have j : 1*(1/a)+2*(2/b)+(7/2)*(3/c) ≤ 1/a*(2/b)*(3/c) := by
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h (show 0≤a*b*c by positivity)]
  have k := bal 1 2 (7/2) 4 15 3 (5/2) 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (1/a) (2/b) (3/c) (by positivity) (by positivity) (by positivity) j
  linarith


noncomputable def gm (x : ℕ → ℝ) (k : ℕ) :=
  (∏ i ∈ range k, x i) ^ ((k:ℝ)⁻¹)
theorem ex615 (x : ℕ → ℝ) (hx : ∀ i, 0 < x i) (n : ℕ) :
    (∑ i ∈ range n, gm x (i+1)) ≤ exp 1 * ∑ i ∈ range n, x i := by
  have pos (k : ℕ) : 0 < gm x k := rpow_pos_of_pos (prod_pos fun i _ => hx i) _
  have eq (k : ℕ) : k * log (gm x k) = log (∏ i ∈ range k, x i) := by
    by_cases t : k=0
    · simp [t]
    unfold gm
    rw [log_rpow (prod_pos fun i _ => hx i)]
    field_simp
  suffices h : (∑ i ∈ range n, gm x (i+1)) + n * gm x n ≤ exp 1 * ∑ i ∈ range n, x i by
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (pos n).le]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,Nat.cast_succ]
    have e := eq (n+1)
    rw [prod_range_succ,log_mul (ne_of_gt (prod_pos fun i _ => hx i)) (hx n).ne',
      ← eq n,Nat.cast_succ] at e
    have f := log_le_sub_one_of_pos (div_pos (pos n) (pos (n+1)))
    have g := log_le_sub_one_of_pos (div_pos (mul_pos (exp_pos 1) (hx n)) (pos (n+1)))
    rw [log_div (pos n).ne' (pos _).ne'] at f
    rw [log_div (mul_pos (exp_pos 1) (hx n)).ne' (pos _).ne',
      log_mul (exp_pos 1).ne' (hx n).ne',log_exp] at g
    have r : (n:ℝ)+2 ≤ n*(gm x n/gm x (n+1))+exp 1*x n/gm x (n+1) := by
      linarith only [e,g,mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) n)]
    rw [← mul_div_assoc,← add_div,le_div_iff₀ (pos _)] at r
    linarith

noncomputable def av (x : ℕ → ℝ) (n : ℕ) := if n=0 then 1 else (∑ i ∈ range n,x i)/n
private theorem avpos (x : ℕ → ℝ) (hx : ∀ i, 0<x i) (n : ℕ) : 0<av x n := by
  unfold av
  split
  · exact one_pos
  · exact div_pos (sum_pos (fun i _ => hx i) (nonempty_range_iff.mpr (by assumption))) (by positivity)
private theorem avstep (x : ℕ → ℝ) (n : ℕ) :
    ((n:ℝ)+1)*av x (n+1) = n*av x n + x n := by
  have q (k : ℕ) : (k:ℝ)*av x k = ∑ i ∈ range k,x i := by
    unfold av
    split
    · subst k; simp
    · field_simp
  rw [q n,← Nat.cast_succ,q,sum_range_succ]

theorem ex622 (x : ℕ → ℝ) (hx : ∀ i,0<x i) (n : ℕ) (hn : n≠0) :
    (∑ i ∈ range n, 1 / av x (i+1)) < 2 * ∑ i ∈ range n, 1/x i := by
  suffices h : (∑ i ∈ range n, 1 / av x (i+1)) + n/(2*av x n) ≤ 2 * ∑ i ∈ range n, 1/x i by
    have := avpos x hx n
    linarith [show (0:ℝ)<n/(2*av x n) by positivity]
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,Nat.cast_succ]
    have aux (a b t m : ℝ) (ha : 0<a) (hb : 0<b) (ht : 0<t) (hm : 0≤m)
        (e : (m+1)*b=m*a+t) : 1/b+(m+1)/(2*b) ≤ m/(2*a)+2*(1/t) := by
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      apply le_of_mul_le_mul_left _ hb
      linarith only [mul_nonneg (mul_nonneg hm ht.le) (sq_nonneg (a-b)),
        mul_nonneg ha.le (sq_nonneg (2*b-t)),congrArg (fun u : ℝ => u*a*t) e]
    linarith only [ih,aux _ _ _ _ (avpos x hx n) (avpos x hx (n+1)) (hx n)
      (Nat.cast_nonneg n) (avstep x n)]

theorem ex623 (x : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, av x (i+1)^2) ≤ 4 * ∑ i ∈ range n, x i^2 := by
  suffices h : (∑ i ∈ range n, av x (i+1)^2) + 2*n*(av x n)^2 ≤ 4 * ∑ i ∈ range n, x i^2 by
    linarith [show (0:ℝ)≤2*n*(av x n)^2 by positivity]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,Nat.cast_succ]
    linarith only [ih,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (av x n-av x (n+1))),
      sq_nonneg (av x (n+1)-2*x n),congrArg (fun u : ℝ => u*av x (n+1)) (avstep x n)]

theorem ex623_cube (x : ℕ → ℝ) (hx : ∀ i,0<x i) (n : ℕ) :
    (∑ i ∈ range n, av x (i+1)^3) ≤ 27/8 * ∑ i ∈ range n, x i^3 := by
  suffices h : (∑ i ∈ range n, av x (i+1)^3) + 3/2*n*(av x n)^3 ≤ 27/8 * ∑ i ∈ range n, x i^3 by
    have := avpos x hx n
    linarith [show (0:ℝ)≤3/2*n*(av x n)^3 by positivity]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,Nat.cast_succ]
    have ha := avpos x hx n
    have hb := avpos x hx (n+1)
    have ht := hx n
    linarith only [ih, show 0 ≤ (n:ℝ)*(av x n-av x (n+1))^2*(av x n+2*av x (n+1)) by positivity,
      show 0 ≤ (2*av x (n+1)-3*x n)^2*(4*av x (n+1)+3*x n) by positivity,
      congrArg (fun u : ℝ => u*av x (n+1)^2) (avstep x n)]



theorem ex621_general (n m : ℕ) (a x : ℕ → ℝ) (hn : n≠0) (hm : m≠0)
    (ha : ∀ i, 0<a i) (hx : ∀ i, 0<x i) (h : ∑ i ∈ range n,x i = (n:ℝ)) :
    let r := fun i => a i ^ ((m:ℝ)⁻¹)
    let k := (n:ℝ)/(∑ i ∈ range n,1/r i)
    let u := fun i => k/r i
    (∀ i, 0<u i) ∧ (∑ i ∈ range n,u i) = (n:ℝ) ∧
    (∑ i ∈ range n,a i*(u i)^(m+1))=n*k^m ∧
    n*k^m ≤ ∑ i ∈ range n,a i*(x i)^(m+1) := by
  intro r k u
  have hr (i : ℕ) : 0<r i := rpow_pos_of_pos (ha i) _
  have pos : 0 < ∑ i ∈ range n,1/r i :=
    sum_pos (fun i _ => one_div_pos.mpr (hr i)) (nonempty_range_iff.mpr hn)
  have hk : 0<k := by unfold k; positivity
  have hu (i : ℕ) : 0<u i := div_pos hk (hr i)
  have su : ∑ i ∈ range n,u i = (n:ℝ) := by
    calc
      _ = k * ∑ i ∈ range n,1/r i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        unfold u
        ring
      _ = _ := div_mul_cancel₀ _ pos.ne'
  have eq (i : ℕ) : a i*(u i)^(m+1)=k^m*u i := by
    have er : (r i)^m=a i := rpow_inv_natCast_pow (ha i).le hm
    rw [pow_succ,← mul_assoc,← er,← mul_pow]
    have p : r i*u i=k := by unfold u; exact mul_div_cancel₀ _ (hr i).ne'
    rw [p]
  refine ⟨hu,su,?_,?_⟩
  · simp_rw [eq]
    rw [← mul_sum,su,mul_comm]
  have f (i : ℕ) : k^m*u i + (m+1:ℝ)*k^m*(x i-u i) ≤ a i*x i^(m+1) := by
    have t := one_add_mul_le_pow (show -2 ≤ x i/u i-1 by linarith [div_pos (hx i) (hu i)]) (m+1)
    rw [show 1+(x i/u i-1)=x i/u i by ring,Nat.cast_succ,div_pow] at t
    have z := mul_le_mul_of_nonneg_left t (show 0≤a i*u i^(m+1) from
      mul_nonneg (ha i).le (pow_nonneg (hu i).le _))
    rw [mul_assoc _ _ (x i^(m+1) / u i^(m+1)), mul_div_cancel₀ _ (pow_ne_zero _ (hu i).ne'),eq] at z
    convert z using 1
    have := hu i
    field_simp
    ring
  have z := sum_le_sum (s:=range n) (fun i _ => f i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,h,su,sub_self,mul_zero,add_zero,
    mul_comm] at z
  exact z

theorem ex621 (x y z a b c : ℝ) (h : x+y+z=3) (s : a+b+c=3)
    (e : a^3=2*b^3) (f : a^3=3*c^3) :
    a^4+2*b^4+3*c^4=3*a^3 ∧ 3*a^3 ≤ x^4+2*y^4+3*z^4 := by
  have aux (u v : ℝ) : 4*v^3*(u-v)+v^4 ≤ u^4 := by
    linarith only [mul_nonneg (sq_nonneg (u-v)) (add_nonneg (sq_nonneg (u+v))
      (show 0≤2*v^2 by positivity))]
  have g : a^4+2*b^4+3*c^4=3*a^3 := by linear_combination a^3*s-b*e-c*f
  refine ⟨g,?_⟩
  linarith only [aux x a,aux y b,aux z c,g,congrArg (fun u : ℝ => a^3*u) s,
    congrArg (fun u : ℝ => a^3*u) h,congrArg (fun u : ℝ => (y-b)*u) e,
    congrArg (fun u : ℝ => (z-c)*u) f]


noncomputable def ps (x : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k,x i
private theorem energy (S v : ℕ → ℝ) (L : ℝ) (n : ℕ) (s0 : S 0=0) (sn : S (n+1)=S n)
    (recS : ∀ i : ℕ, 2*S (i+1)-S i-S (i+2)=L*S (i+1)) :
    (∑ i ∈ range n, (v (i+1)*S (i+1)-v i*S i)^2) =
    L*(∑ i ∈ range n, (v (i+1)*S (i+1))^2)+
      ∑ i ∈ range n,S i*S (i+1)*(v (i+1)-v i)^2 := by
  let E := fun i => v i^2*S i*(S (i+1)-S i)
  have f (i : ℕ) : (v (i+1)*S (i+1)-v i*S i)^2 =
      L*(v (i+1)*S (i+1))^2+S i*S (i+1)*(v (i+1)-v i)^2+(E (i+1)-E i) := by
    unfold E
    linear_combination v (i+1)^2*S (i+1)*recS i
  simp_rw [f]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_range_sub]
  simp [E,sn,s0]

theorem ex624 (n : ℕ) (hn : 0<n) :
    let T := 1/(4*sin (π/(2*(2*(n:ℝ)+1)))^2)
    (∀ x : ℕ → ℝ, (∑ i ∈ range n,ps x (i+1)^2) ≤ T*(∑ i ∈ range n,x i^2)) ∧
    ∀ t : ℝ, (∀ x : ℕ → ℝ, (∑ i ∈ range n,ps x (i+1)^2) ≤ t*(∑ i ∈ range n,x i^2)) → T≤t := by
  let a := π/(2*(n:ℝ)+1)
  let S := fun i : ℕ => sin (i*a)
  let L := 4*sin (a/2)^2
  have hπ := pi_pos
  have ha : 0<a := by unfold a; positivity
  have e : (2*(n:ℝ)+1)*a=π := by unfold a; field_simp
  have k : (n:ℝ)*a<π := by linarith [show 0<(n:ℝ)*a by positivity]
  have hl : 0<L := by
    have := sin_pos_of_pos_of_lt_pi (show 0<a/2 by positivity)
      (show a/2<π by linarith [show 0<(n:ℝ)*a by positivity])
    unfold L
    positivity
  have p (i : ℕ) (hi : 0 < i) (hi' : i≤n) : 0 < S i := by
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi') ha.le) k
  have s0 : S 0=0 := by simp [S]
  have sn : S (n+1)=S n := by
    unfold S
    rw [Nat.cast_succ,show ((n:ℝ)+1)*a=π-n*a by linarith,sin_pi_sub]
  have recS (i : ℕ) : 2*S (i+1)-S i-S (i+2)=L*S (i+1) := by
    have u : cos a=1-2*sin (a/2)^2 := by
      linarith only [show cos a=cos (a/2)^2-sin (a/2)^2 by
                       convert cos_two_mul' (a/2) using 2; ring,sin_sq (a/2)]
    have f : S i=sin (((i:ℝ)+1)*a-a) := by unfold S; congr 1; ring
    have g : S (i+2)=sin (((i:ℝ)+1)*a+a) := by unfold S; push_cast; congr 1; ring
    rw [f,g,sin_sub,sin_add,u]
    unfold L S
    rw [Nat.cast_succ]
    ring
  have eq : π/(2*(2*(n:ℝ)+1))=a/2 := by unfold a; field_simp; left; ring
  dsimp only
  rw [eq]
  change (∀ x : ℕ → ℝ, (∑ i ∈ range n,ps x (i+1)^2) ≤ 1/L*(∑ i ∈ range n,x i^2)) ∧
    ∀ t : ℝ, (∀ x : ℕ → ℝ, (∑ i ∈ range n,ps x (i+1)^2) ≤ t*(∑ i ∈ range n,x i^2)) → 1/L≤t
  constructor
  · intro x
    let v := fun i => ps x i / S i
    have q (i : ℕ) (hi : i≤n) : v i*S i=ps x i := by
      by_cases h : i=0
      · simp [h,v,ps]
      exact div_mul_cancel₀ _ (p i (Nat.pos_of_ne_zero h) hi).ne'
    have d (i : ℕ) (hi : i∈range n) : v (i+1)*S (i+1)-v i*S i=x i := by
      have j := mem_range.mp hi
      rw [q _ j,q _ j.le]
      simp [ps,sum_range_succ]
    have w := energy S v L n s0 sn recS
    rw [sum_congr rfl (fun i hi => congrArg (fun r : ℝ => r^2) (d i hi)),
      sum_congr rfl (fun i hi => congrArg (fun r : ℝ => r^2) (q (i+1) (mem_range.mp hi)))] at w
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hl,mul_comm,w]
    apply le_add_of_nonneg_right
    apply sum_nonneg
    intro i hi
    have j := mem_range.mp hi
    have m := p (i+1) (Nat.succ_pos i) j
    have r : 0≤S i := by
      rcases Nat.eq_zero_or_pos i with h|h
      · rw [h,s0]
      exact (p i h j.le).le
    positivity
  · intro t ht
    let c := fun i => S (i+1)-S i
    have u (i : ℕ) : ps c i=S i := by unfold ps c; rw [sum_range_sub,s0,sub_zero]
    have w := energy S (fun _ => 1) L n s0 sn recS
    simp only [one_mul,sub_self,zero_pow (by decide : 2≠0),mul_zero,sum_const_zero,add_zero] at w
    have d := ht c
    simp_rw [u] at d
    unfold c at d
    rw [w,← mul_assoc] at d
    have q : 0<∑ i ∈ range n,S (i+1)^2 :=
      sum_pos (fun i hi => pow_pos (p (i+1) (Nat.succ_pos i) (mem_range.mp hi)) _)
        (nonempty_range_iff.mpr hn.ne')
    rw [div_le_iff₀ hl]
    apply le_of_mul_le_mul_right _ q
    rw [one_mul]
    exact d


theorem ex711 (x : ℝ) (hx : 0<x) : (exp (-1)) ^ (exp (-1)) ≤ x ^ x := by
  rw [rpow_def_of_pos (exp_pos _),rpow_def_of_pos hx,log_exp,exp_le_exp]
  have e := log_le_sub_one_of_pos (div_pos (exp_pos (-1)) hx)
  rw [log_div (exp_pos _).ne' hx.ne', log_exp,le_sub_iff_add_le,le_div_iff₀ hx] at e
  linarith

theorem ex714 (a b c : ℝ) (h : a≤b) (j : b≤c) (s : a+b+c=6) (t : a*b+b*c+c*a=9) :
    0≤a ∧ a≤1 ∧ 1≤b ∧ b≤3 ∧ 3≤c ∧ c≤4 := by
  have qa : 3*a*(4-a)=(b-c)^2 := by linear_combination -(a+b+c+6+2*a)*s+4*t
  have qc : 3*c*(4-c)=(a-b)^2 := by linear_combination -(a+b+c+6+2*c)*s+4*t
  have ra : 3*(a-1)*(a-3)=(b-a)*(c-a) := by linear_combination 2*a*s-t
  have rb : 3*(b-1)*(b-3)=(b-a)*(b-c) := by linear_combination 2*b*s-t
  have rc : 3*(c-1)*(c-3)=(c-a)*(c-b) := by linear_combination 2*c*s-t
  have f := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (h.trans j))
  have g := mul_nonneg (sub_nonneg.mpr (h.trans j)) (sub_nonneg.mpr j)
  have l := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr j)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · nlinarith [sq_nonneg (b-c)]
  · apply le_of_not_gt
    intro kk
    have m := sub_pos.mpr kk
    nlinarith [mul_pos m (show 0<3-a by linarith)]
  · nlinarith [sq_nonneg (b-1)]
  · nlinarith [sq_nonneg (b-3)]
  · apply le_of_not_gt
    intro kk
    have m := sub_pos.mpr kk
    nlinarith [mul_pos m (show 0<c-1 by linarith)]
  · nlinarith [sq_nonneg (a-b),sq_nonneg (c-4)]

theorem ex726 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : (a+b+c)*(1/a+1/b+1/c)=16) :
    (13-√5)/2 ≤ a/b+b/c+c/a ∧ a/b+b/c+c/a ≤ (13+√5)/2 := by
  have aux (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z)
      (e : x*y*z=1) (s : x+y+z+(x*y+y*z+z*x)=13) :
      (13-√5)/2 ≤ x+y+z ∧ x+y+z ≤ (13+√5)/2 := by
    let p := x+y+z
    let q := x*y+y*z+z*x
    have disc : 0 ≤ p^2*q^2-4*(p^3*(x*y*z)+q^3)+18*p*q*(x*y*z)-27*(x*y*z)^2 := by
      convert sq_nonneg ((x-y)*(y-z)*(z-x)) using 1
      unfold p q
      ring
    rw [e] at disc
    have ps : p+q=13 := s
    have D : 0 ≤ (p*q-41)*(p*q+215) := by
      linarith only [disc,congrArg (fun u : ℝ => u^3) ps,congrArg (fun u : ℝ => u*p*q) ps]
    have k := nonneg_of_mul_nonneg_left D (show 0 < p*q+215 by unfold p q; positivity)
    have w : (2*p-13)^2 ≤ 5 := by linarith only [k,congrArg (fun u : ℝ => u*p) ps]
    change (13-√5)/2 ≤ p ∧ p ≤ (13+√5)/2
    have v := sq_sqrt (show (0:ℝ)≤5 by norm_num)
    have r := sqrt_nonneg 5
    have u : |2*p-13| ≤ √5 := by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt w
    obtain ⟨l,j⟩ := abs_le.mp u
    constructor
    · linear_combination l/2
    · linear_combination j/2
  apply aux _ _ _ (by positivity) (by positivity) (by positivity)
  · field_simp
  · field_simp at h ⊢
    linear_combination a*b*c*h

theorem ex726_sharp (r : ℝ) (hr : 0<r) (e : r^2=3*r-1) :
    (r^2+r+1)*(1/r^2+1/r+1)=16 ∧ r^2/r+r/1+1/r^2=8-r := by
  constructor
  · field_simp
    linear_combination r*(r^2+5*r+1)*e
  · field_simp
    linear_combination r*(3*r+1)*e

theorem ex712_original_false :
    ((1:ℝ)/2)^1 + (1/2:ℝ)^1 + (1/2:ℝ)^1 <
      ((1:ℝ)/2)^0 + (1/2:ℝ)^0 + (1/2:ℝ)^0 := by norm_num

theorem ex724_original_false :
    ((2:ℝ)+1+1)*(1/2+1+1) ≤ ((3:ℝ)+√10-3)^2 ∧ ¬((2:ℝ)<1+1) := by
  rw [show (3:ℝ)+√10-3=√10 by ring,sq_sqrt (by norm_num)]
  norm_num


theorem ex712_general (a : ℕ → ℝ) (ha : ∀ i,0<a i) (n : ℕ) (hn : 2≤n)
    (s t : ℝ) (hst : t≤s) (ht : 0≤t) :
    (∑ i ∈ range n, a i ^ t / ((∑ j ∈ range n,a j ^ t)-a i ^ t)) ≤
      ∑ i ∈ range n, a i ^ s / ((∑ j ∈ range n,a j ^ s)-a i ^ s) := by
  let x := fun i => a i ^ s
  let y := fun i => a i ^ t
  let X := ∑ i ∈ range n,x i
  let Y := ∑ i ∈ range n,y i
  let w := fun i => 1/((X-x i)*(Y-y i))
  have pos (r : ℝ) (i : ℕ) (hi : i∈range n) :
      0 < (∑ j ∈ range n,a j ^ r)-a i ^ r := by
    rw [← add_sum_erase _ _ hi,add_sub_cancel_left]
    apply sum_pos (fun j _ => rpow_pos_of_pos (ha j) _)
    by_cases h : i=0
    · exact ⟨1,mem_erase.mpr ⟨by simp [h],mem_range.mpr hn⟩⟩
    exact ⟨0,mem_erase.mpr ⟨Ne.symm h,mem_range.mpr (by omega)⟩⟩
  have ord (i j : ℕ) (hi : i∈range n) (hj : j∈range n) (e : a i≤a j) :
      w i≤w j ∧ x i*y j≤x j*y i := by
    constructor
    · apply one_div_le_one_div_of_le (mul_pos (pos s j hj) (pos t j hj))
      exact mul_le_mul (sub_le_sub_left (rpow_le_rpow (ha i).le e (ht.trans hst)) X)
        (sub_le_sub_left (rpow_le_rpow (ha i).le e ht) Y) (pos t j hj).le (pos s i hi).le
    · have r := rpow_le_rpow (ha i).le e (sub_nonneg.mpr hst)
      rw [rpow_sub (ha i),rpow_sub (ha j),div_le_div_iff₀
        (rpow_pos_of_pos (ha i) _) (rpow_pos_of_pos (ha j) _)] at r
      exact r
  let f := fun i j => w i*(x i*y j-x j*y i)
  have p (i j : ℕ) (hi : i∈range n) (hj : j∈range n) : 0≤f i j+f j i := by
    unfold f
    rcases le_total (a i) (a j) with h|h
    · obtain ⟨r,q⟩ := ord i j hi hj h
      linarith only [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr q)]
    obtain ⟨r,q⟩ := ord j i hj hi h
    linarith only [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr q)]
  have d : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n,(f i j+f j i) :=
    sum_nonneg fun i hi => sum_nonneg fun j hj => p i j hi hj
  simp_rw [sum_add_distrib] at d
  rw [sum_comm (f:=fun i j => f j i)] at d
  have l : 0 ≤ ∑ i ∈ range n,∑ j ∈ range n,f i j := by linarith only [d]
  apply sub_nonneg.mp
  rw [← sum_sub_distrib]
  refine le_trans l (le_of_eq (sum_congr rfl ?_))
  intro i hi
  unfold f
  rw [← mul_sum,sum_sub_distrib,← mul_sum,← sum_mul]
  change w i * (x i*Y-X*y i) = x i/(X-x i)-y i/(Y-y i)
  have u : 0<X-x i := pos s i hi
  have v : 0<Y-y i := pos t i hi
  unfold w
  field_simp
  ring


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

theorem ex713 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    ((a*b*c+b*c*d+c*d*a+d*a*b)/4)^2 ≤ ((a*b+b*c+c*d+d*a+a*c+b*d)/6)^3 := by
  apply sub_nonneg.mp
  exact sort4 (fun a b c d => ((a*b+b*c+c*d+d*a+a*c+b*d)/6)^3 -
    ((a*b*c+b*c*d+c*d*a+d*a*b)/4)^2)
    (by intros; ring) (by intros; ring) (by intros; ring)
    (by intros; ring_nf; positivity) a b c d ha hb hc hd

theorem ex722 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : 2*(a*b+b*c+c*d+d*a+a*c+b*d)+(a*b*c+b*c*d+c*d*a+d*a*b)=16) :
    2/3*(a*b+b*c+c*d+d*a+a*c+b*d) ≤ a+b+c+d := by
  have aux (A B C : ℝ) (p : 0<A) (q : 0<B) (r : 0<C) (e : 2*B+C=16)
      (g : 0≤36*A^2*B^2+27*A^3*C-128*B^3) : 2/3*B ≤ A := by
    by_contra! j
    have k : 0<2*B-3*A := by linarith
    linarith only [g,congrArg (fun u : ℝ => 8*B^3*u) e,
      show 0<(2*B-3*A)*((2*B+3*A)*4*B^2+(4*B^2+6*A*B+9*A^2)*C) by positivity]
  apply aux _ _ _ (by positivity) (by positivity) (by positivity) h
  exact sort4 (fun a b c d => 36*(a+b+c+d)^2*(a*b+b*c+c*d+d*a+a*c+b*d)^2+
      27*(a+b+c+d)^3*(a*b*c+b*c*d+c*d*a+d*a*b)-128*(a*b+b*c+c*d+d*a+a*c+b*d)^3)
    (by intros; ring) (by intros; ring) (by intros; ring)
    (by intros; ring_nf; positivity) a b c d ha.le hb.le hc.le hd.le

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

theorem ex723 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    8*(a*b+b*c+c*a) ≤ a^3+b^3+c^3+9*a*b*c+4*(a+b+c) := by
  have g := sort3 (fun a b c => (a+b+c)*(a^3+b^3+c^3+9*a*b*c)-4*(a*b+b*c+c*a)^2)
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc
  dsimp only at g
  by_cases h : 0 < a+b+c
  · apply le_of_mul_le_mul_left _ h
    linarith only [g,sq_nonneg (a*b+b*c+c*a-(a+b+c))]
  have ea : a=0 := by linarith
  have eb : b=0 := by linarith
  have ec : c=0 := by linarith
  simp [ea,eb,ec]


private theorem triAux (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : b+c≤a) (x : ℕ → ℝ) (hx : ∀ i,0<x i) (s : Finset ℕ) :
    ((s.card:ℝ)+√10)^2 ≤ (a+b+c+∑ i ∈ s,x i)*(1/a+1/b+1/c+∑ i ∈ s,1/x i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [card_empty,Nat.cast_zero,zero_add,sum_empty,add_zero,sq_sqrt (show (0:ℝ)≤10 by norm_num)]
    field_simp
    obtain ⟨t,ht,et⟩ := exists_nonneg_add_of_le h
    rw [← et,le_div_iff₀ (by positivity)]
    have m : 0 ≤ 2*(b+c)*(b-c)^2+3*t*((b-c)^2+b*c)+t^2*(b+c) := by positivity
    linarith only [m]
  | @insert i s hi ih =>
    rw [card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one,sum_insert hi,sum_insert hi]
    have aux (A B p u : ℝ) (hA : 0<A) (hB : 0<B) (hp : 0<p) (hu : 0<u)
        (h : p^2 ≤ A*B) : (p+1)^2 ≤ (A+u)*(B+1/u) := by
      field_simp
      all_goals try rw [le_div_iff₀ (by positivity)]
      apply le_of_mul_le_mul_left _ hB
      linarith only [sq_nonneg (B*u-p),h,mul_le_mul_of_nonneg_left h (mul_pos hB hu).le]
    have p := sum_nonneg (s:=s) (fun j _ => (hx j).le)
    have q := sum_nonneg (s:=s) (fun j _ => (one_div_pos.mpr (hx j)).le)
    convert aux _ _ _ _ (by positivity) (by positivity) (by positivity) (hx i) ih using 1 <;> ring

theorem ex724 (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i,0<x i)
    (h : (∑ i ∈ range n,x i)*(∑ i ∈ range n,1/x i) < ((n:ℝ)+√10-3)^2)
    (i j k : ℕ) (hi : i<n) (hj : j<n) (hk : k<n)
    (ij : i≠j) (jk : j≠k) (ik : i≠k) : x i < x j+x k := by
  apply lt_of_not_ge
  intro e
  let s := (((range n).erase i).erase j).erase k
  have mi : i ∈ range n := mem_range.mpr hi
  have mj : j ∈ (range n).erase i := mem_erase.mpr ⟨Ne.symm ij,mem_range.mpr hj⟩
  have mk : k ∈ ((range n).erase i).erase j :=
    mem_erase.mpr ⟨Ne.symm jk,mem_erase.mpr ⟨Ne.symm ik,mem_range.mpr hk⟩⟩
  have f (u : ℕ → ℝ) : (∑ r ∈ range n,u r)=u i+u j+u k+∑ r ∈ s,u r := by
    rw [← add_sum_erase _ u mi,← add_sum_erase _ u mj,← add_sum_erase _ u mk]
    unfold s
    ring
  have g : (s.card:ℝ)+√10=(n:ℝ)+√10-3 := by
    have r : s.card+1+1+1=n := by
      unfold s
      rw [card_erase_add_one mk,card_erase_add_one mj,card_erase_add_one mi,card_range]
    have t := congrArg Nat.cast (α:=ℕ) (β:=ℝ) r
    push_cast at t
    linarith
  have v := triAux _ _ _ (hx i) (hx j) (hx k) e x hx s
  rw [g,← f x,← f (fun r => 1/x r)] at v
  exact (not_lt.mpr v) h

theorem ex611_note (k l t : ℝ) (hk : 0<k) (hl : 0<l) (ht : 0<t)
    (h : 2*t^3+(k+l+1)*t^2-k*l=0) :
    (∀ x y z : ℝ, x*y+y*z+z*x=1 → 2*t ≤ k*x^2+l*y^2+z^2) ∧
    ∃ x y z : ℝ, 0<x ∧ 0<y ∧ 0<z ∧ x*y+y*z+z*x=1 ∧ 2*t=k*x^2+l*y^2+z^2 := by
  let A := t/(k+t)
  let B := t/(l+t)
  let C := t/(1+t)
  have ha : 0<A := by unfold A; positivity
  have hb : 0<B := by unfold B; positivity
  have hc : 0<C := by unfold C; positivity
  have a : (k+t)*A=t := mul_div_cancel₀ _ (by positivity)
  have b : (l+t)*B=t := mul_div_cancel₀ _ (by positivity)
  have c : (1+t)*C=t := mul_div_cancel₀ _ (by positivity)
  have s : A+B+C=1 := by
    unfold A B C
    field_simp
    linarith
  constructor
  · intro x y z g
    let u := x+y+z
    have r := mul_nonneg (show 0≤k+t by positivity) (sq_nonneg (x-u*A))
    have q := mul_nonneg (show 0≤l+t by positivity) (sq_nonneg (y-u*B))
    have p := mul_nonneg (show 0≤1+t by positivity) (sq_nonneg (z-u*C))
    have f : t*u^2=t*(x^2+y^2+z^2)+2*t := by unfold u; linear_combination 2*t*g
    have d : t*u*(x+y+z)=t*u^2 := by unfold u; ring
    linarith only [r,q,p,f,d,congrArg (fun w : ℝ => w*u^2*t) s,
      congrArg (fun w : ℝ => w*(u^2*A-2*x*u)) a,congrArg (fun w : ℝ => w*(u^2*B-2*y*u)) b,
      congrArg (fun w : ℝ => w*(u^2*C-2*z*u)) c]
  · let v := √(A*B+B*C+C*A)
    have hv : 0<v := by unfold v; positivity
    have e : v^2=A*B+B*C+C*A := sq_sqrt (by positivity)
    refine ⟨A/v,B/v,C/v,by positivity,by positivity,by positivity,?_,?_⟩
    · field_simp; linarith
    · field_simp
      rw [e]
      linear_combination -A*a-B*b-C*c+t*(A+B+C)*s

theorem ex612_note (k l x y z t : ℝ) (hk : 0<k) (hl : 0<l) :
    √(2*k*l/(k+l))*(x*y+y*z+z*t+t*x) ≤ x^2+k*y^2+z^2+l*t^2 := by
  let r := √(2*k*l/(k+l))
  have e : r^2*(k+l)=2*k*l := by unfold r; rw [sq_sqrt (by positivity)]; field_simp
  apply le_of_mul_le_mul_left _ (show 0<k+l by positivity)
  change (k+l)*(r*(x*y+y*z+z*t+t*x)) ≤ _
  linarith only [mul_nonneg (show 0≤k+l by positivity) (sq_nonneg (2*x-r*(y+t))),
    mul_nonneg (show 0≤k+l by positivity) (sq_nonneg (2*z-r*(y+t))),sq_nonneg (k*y-l*t),
    congrArg (fun w : ℝ => w*(y+t)^2) e]

theorem ex726_roots :
    (0<(3+√5)/2 ∧ ((3+√5)/2)^2=3*((3+√5)/2)-1 ∧ 8-(3+√5)/2=(13-√5)/2) ∧
    (0<(3-√5)/2 ∧ ((3-√5)/2)^2=3*((3-√5)/2)-1 ∧ 8-(3-√5)/2=(13+√5)/2) := by
  have s := sq_sqrt (show (0:ℝ)≤5 by norm_num)
  refine ⟨⟨by positivity,by linarith,by ring⟩,⟨?_,by linarith,by ring⟩⟩
  nlinarith


-- Original directions fail at (1,0,0) and (1/2,1/2,1/2), respectively.
theorem ex723_original_false :
    ¬ ((1:ℝ)^3+0^3+0^3+9*1*0*0+4*(1+0+0) ≤ 8*(1*0+0*0+0*1)) := by norm_num

theorem ex725_original_false :
    let a : ℝ := 1/2
    21*a*a+2*a*a+8*a*a≤12 ∧ ¬ (1/a+2/a+3/a ≤ 15/2) := by norm_num

theorem ex614_original_false :
    let a : ℝ := 3
    let d : ℝ := 6
    let x : ℝ := 3
    2/d=1/(a+d)+1/(a+d)+1/(a+d) ∧ a*x+a*x+a*x=x*x*x ∧
      x+x+x < √((d+a)*(d+a)*(d+a)) := by
  dsimp
  refine ⟨by norm_num,by norm_num,?_⟩
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem ex611_wrong_root :
    let k : ℝ := 10
    let t : ℝ := 2
    2*t^3+(k+k+1)*t^2-k*k=0 ∧ 2*t^3+(k+k+1)*t-k*k≠0 := by norm_num

theorem ex611_unique (k l t u : ℝ) (hk : 0<k) (hl : 0<l) (ht : 0<t) (hu : 0<u)
    (h : 2*t^3+(k+l+1)*t^2-k*l=0) (g : 2*u^3+(k+l+1)*u^2-k*l=0) : t=u := by
  have r : 0 < 2*(t^2+t*u+u^2)+(k+l+1)*(t+u) := by positivity
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (t-u)*(2*(t^2+t*u+u^2)+(k+l+1)*(t+u))=0 by
    linear_combination h-g)).resolve_right r.ne'


end PartB

#print axioms PartB.ex601
#print axioms PartB.ex611
#print axioms PartB.ex612
#print axioms PartB.ex613
#print axioms PartB.ex614
#print axioms PartB.ex725
#print axioms PartB.ex615
#print axioms PartB.ex622
#print axioms PartB.ex623
#print axioms PartB.ex623_cube
#print axioms PartB.ex621_general
#print axioms PartB.ex621
#print axioms PartB.ex624
#print axioms PartB.ex711
#print axioms PartB.ex714
#print axioms PartB.ex726
#print axioms PartB.ex726_sharp
#print axioms PartB.ex712_original_false
#print axioms PartB.ex724_original_false
#print axioms PartB.ex712_general
#print axioms PartB.ex713
#print axioms PartB.ex722
#print axioms PartB.ex721
#print axioms PartB.ex723
#print axioms PartB.ex724
#print axioms PartB.ex611_note
#print axioms PartB.ex612_note
#print axioms PartB.ex726_roots
#print axioms PartB.ex723_original_false
#print axioms PartB.ex725_original_false
#print axioms PartB.ex614_original_false
#print axioms PartB.ex611_wrong_root
#print axioms PartB.ex611_unique
