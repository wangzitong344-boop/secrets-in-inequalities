import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
open Finset
namespace VolOneA

theorem ex421 (a b c : ℝ) (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (ua : a≤2) (ub : b≤2) (uc : c≤2) :
    a^3+b^3+c^3 ≤ 5*a*b*c := by
  have f (x : ℝ) (l : 1≤x) (u : x≤2) : x^3 ≤ 7*x-6 := by
    linarith only [show 0≤ (x-1)*(2-x)*(x+3) from mul_nonneg
      (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)) (by linarith)]
  have p (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0 ≤ x*y*z := by positivity
  have ax := sub_nonneg.mpr ha
  have bx := sub_nonneg.mpr hb
  have cx := sub_nonneg.mpr hc
  have ay := sub_nonneg.mpr ua
  have by' := sub_nonneg.mpr ub
  have cy := sub_nonneg.mpr uc
  linarith only [f a ha ua, f b hb ub, f c hc uc,p _ _ _ ay by' cy,
    p _ _ _ ax bx cy,p _ _ _ ay bx cx,p _ _ _ ax by' cx,p _ _ _ ax bx cx]

theorem ex422 (a b c : ℝ) (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (ua : a≤2) (ub : b≤2) (uc : c≤2) :
    (a+b+c)*(1/a+1/b+1/c) ≤ 10 := by
  have aux (x y : ℝ) (hx : 1≤x) (hy : 1≤y) (ux : x≤2) (uy : y≤2) :
      x/y+y/x ≤ 2+((x-1)*(2-y)+(y-1)*(2-x))/2 := by
    have g (u v : ℝ) (hu : 1≤u) (hv : 1≤v) (wu : u≤2) (wv : v≤2) (h : v≤u) :
        u/v+v/u ≤ 2+((u-1)*(2-v)+(v-1)*(2-u))/2 := by
      have pu : 0<u := by linarith
      have pv : 0<v := by linarith
      have ht : 2*(u-v) ≤ u*v := by nlinarith
      apply le_trans (b := 2+(u-v)/2)
      · rw [div_add_div _ _ pv.ne' pu.ne',div_le_iff₀ (by positivity)]
        linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h)]
      · nlinarith
    rcases le_total y x with q|q
    · exact g x y hx hy ux uy q
    · linarith only [g y x hy hx uy ux q]
  have h : 0 ≤ (a-1)*(b-1)*(c-1)+(2-a)*(2-b)*(2-c) :=
    add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)) (sub_nonneg.mpr hc))
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr ua) (sub_nonneg.mpr ub)) (sub_nonneg.mpr uc))
  simp only [add_div,add_mul,mul_add,←mul_div_assoc,mul_one,div_self (show a ≠ 0 by linarith),
    div_self (show b ≠ 0 by linarith),div_self (show c ≠ 0 by linarith)]
  linarith only [aux a b ha hb ua ub,aux b c hb hc ub uc,aux c a hc ha uc ua,h]

private theorem oddchain (x : ℕ → ℝ) (h : ∀ i, -1 ≤ x i ∧ x i ≤ 1) (k : ℕ) :
    1+x 0*x (2*k+1) ≤ ∑ i ∈ range (2*k+1), (1+x i*x (i+1)) := by
  have step (u v w : ℝ) (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1)
      (hw : -1 ≤ w ∧ w ≤ 1) : 0 ≤ 1+u*v+v*w+u*w := by
    linarith only [mul_nonneg (mul_nonneg (show 0≤1+u by linarith) (show 0≤1+v by linarith))
      (show 0≤1+w by linarith),mul_nonneg (mul_nonneg (show 0≤1-u by linarith)
      (show 0≤1-v by linarith)) (show 0≤1-w by linarith)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega,sum_range_succ,sum_range_succ]
    let j := 2*k+1
    have h₁ := step (x 0) (x j) (x (j+1)) (h _) (h _) (h _)
    have h₂ := step (-x 0) (x (j+1)) (x (j+1+1)) (by constructor <;> linarith [h 0]) (h _) (h _)
    unfold j at *
    linarith

theorem ex423 (x : ℕ → ℝ) (h : ∀ i, -1 ≤ x i ∧ x i ≤ 1) :
    -2003 ≤ (∑ i ∈ range 2004, x i*x (i+1))+x 2004*x 0 := by
  have g := oddchain x h 1001
  have step (a b c : ℝ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
      (hc : -1 ≤ c ∧ c ≤ 1) : 0 ≤ 1+a*b+b*c+c*a := by
    linarith only [mul_nonneg (mul_nonneg (show 0≤1+a by linarith) (show 0≤1+b by linarith))
      (show 0≤1+c by linarith),mul_nonneg (mul_nonneg (show 0≤1-a by linarith)
      (show 0≤1-b by linarith)) (show 0≤1-c by linarith)]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at g
  norm_num at g
  rw [show 2004=2003+1 by rfl,sum_range_succ]
  change -2003 ≤ ((∑ i ∈ range 2003,x i*x (i+1))+x 2003*x 2004)+x 2004*x 0
  linarith [step _ _ _ (h 0) (h 2003) (h 2004)]

private theorem cubeCap {ι : Type} (s : Finset ι) (x : ι → ℝ) (h : ∀ i, 0≤x i ∧ x i≤1)
    (k : ℤ) : ∑ i ∈ s, (x i)^2 ≤ k+((∑ i ∈ s,x i)-(k:ℝ))^2 := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [sum_empty]
    rcases le_total 0 k with j|j
    · have u : (0:ℝ) ≤ k := by exact_mod_cast j
      nlinarith
    · by_cases e : k=0
      · simp [e]
      have u : (k:ℝ) ≤ -1 := by exact_mod_cast (show k≤-1 by omega)
      nlinarith
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    rcases le_total (k:ℝ) (∑ j ∈ s,x j) with j|j
    · nlinarith [ih k,(h i).1]
    · have g := ih (k-1)
      push_cast at g
      nlinarith [(h i).2]



theorem ex423_eq : ∃ x : ℕ → ℝ, (∀ i, -1 ≤ x i ∧ x i ≤ 1) ∧
    (∑ i ∈ range 2004, x i*x (i+1))+x 2004*x 0 = -2003 := by
  let x := fun i : ℕ => (-1 : ℝ)^i
  have h (i : ℕ) : (x i)^2 = 1 := by unfold x; rw [←pow_mul,mul_comm,pow_mul];norm_num
  have ht (i : ℕ) : x i*x (i+1) = -1 := by
    have g : x (i+1)=x i*(-1) := pow_succ _ _
    rw [g]
    nlinarith [h i]
  refine ⟨x,fun i => by constructor <;> nlinarith [h i],?_⟩
  simp_rw [ht]
  rw [sum_const,card_range,nsmul_eq_mul]
  unfold x
  norm_num

private theorem intProduct (n : ℕ) (k : ℤ) :
    (k:ℝ)*(n-k) ≤ ((n/2:ℕ):ℝ)*(((n+1)/2:ℕ):ℝ) := by
  have h : (n:ℤ) = (↑(n/2:ℕ):ℤ)+↑((n+1)/2:ℕ) := by omega
  have g : (0:ℤ) ≤ (k-↑(n/2:ℕ))*(k-↑((n+1)/2:ℕ)) := by
    rcases le_total k (↑(n/2:ℕ):ℤ) with u|u
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · by_cases v : k=(↑(n/2:ℕ):ℤ)
      · simp [v]
      · exact mul_nonneg (by omega) (by omega)
  have gg : k*((n:ℤ)-k) ≤ (↑(n/2:ℕ):ℤ)*↑((n+1)/2:ℕ) := by rw [h]; linarith
  have hh := Int.cast_le (R := ℝ) |>.mpr gg
  push_cast at hh
  exact hh

theorem ex424 (n : ℕ) (hn : 1≤n) (a b : ℝ) (hab : a<b)
    (x : ℕ → ℝ) (hx : ∀ i, a ≤ x i ∧ x i ≤ b) :
    n*(∑ i ∈ range n, (x i)^2)-(∑ i ∈ range n, x i)^2 ≤
      ((n/2:ℕ):ℝ)*(((n+1)/2:ℕ):ℝ)*(a-b)^2 := by
  let y := fun i => (x i-a)/(b-a)
  have hy (i) : 0 ≤ y i ∧ y i ≤ 1 := by
    unfold y
    exact ⟨div_nonneg (sub_nonneg.mpr (hx i).1) (sub_nonneg.mpr hab.le),
      (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith [hx i])⟩
  let s := ∑ i ∈ range n, y i
  let k := ⌊s⌋
  let r := s-(k:ℝ)
  have hr : 0 ≤ r := sub_nonneg.mpr (Int.floor_le _)
  have hu : r ≤ 1 := by unfold r k; linarith [Int.lt_floor_add_one s]
  have h := cubeCap (range n) y hy k
  have h₁ := intProduct n k
  have h₂ := intProduct n (k+1)
  push_cast at h₂
  have g : n*(∑ i ∈ range n, (y i)^2)-s^2 ≤
      ((n/2:ℕ):ℝ)*(((n+1)/2:ℕ):ℝ) := by
    have g₁ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu)
    have g₂ := mul_le_mul_of_nonneg_left h₂ hr
    have g₃ := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤n by positivity)
    have g₄ := mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hu))
      (show (0:ℝ)≤n-1 by exact sub_nonneg.mpr (by exact_mod_cast hn))
    unfold r s at *
    linarith only [g₁,g₂,g₃,g₄]
  have eq₁ : ∑ i ∈ range n, x i = (b-a)*s+n*a := by
    unfold s
    rw [mul_sum]
    have e : (n:ℝ)*a = ∑ _i ∈ range n, a := by simp
    rw [e,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold y
    rw [mul_div_cancel₀ _ (sub_pos.mpr hab).ne']
    ring
  have eq₂ : ∑ i ∈ range n,(x i)^2 =
      (b-a)^2*(∑ i ∈ range n,(y i)^2)+2*(b-a)*a*s+n*a^2 := by
    unfold s
    have e : (n:ℝ)*a^2 = ∑ _i ∈ range n, a^2 := by simp
    rw [mul_sum,mul_sum,e,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have f : x i=(b-a)*y i+a := by unfold y; rw [mul_div_cancel₀ _ (sub_pos.mpr hab).ne'];ring
    rw [f]
    ring
  rw [eq₁,eq₂]
  linear_combination (a-b)^2 * g

private theorem twoLevel (n k : ℕ) (hk : k≤n) (a b : ℝ) :
    (∑ i ∈ range n, if i<k then a else b) = (k:ℝ)*a+(n-k)*b := by
  have h : n=k+(n-k) := by omega
  conv_lhs => rw [h,sum_range_add]
  have e₁ : (∑ i ∈ range k, if i<k then a else b) = (k:ℝ)*a := by
    rw [sum_congr rfl (g := fun _ => a) (fun i hi => if_pos (mem_range.mp hi))]
    simp
  rw [e₁,sum_congr (s₁ := range (n-k)) rfl (g := fun _ => b) (fun i _ => if_neg (by omega))]
  simp [Nat.cast_sub hk]

theorem ex424_eq (n : ℕ) (a b : ℝ) (hab : a<b) :
    ∃ x : ℕ → ℝ, (∀ i, a ≤ x i ∧ x i ≤ b) ∧
    n*(∑ i ∈ range n, (x i)^2)-(∑ i ∈ range n, x i)^2 =
      ((n/2:ℕ):ℝ)*(((n+1)/2:ℕ):ℝ)*(a-b)^2 := by
  refine ⟨fun i => if i<n/2 then a else b,fun i => by dsimp; split <;> constructor <;> linarith,?_⟩
  have e : (↑((n+1)/2:ℕ):ℝ) = (n:ℝ)-(↑(n/2:ℕ):ℝ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show (n+1)/2+n/2=n by omega)
  simp only [ite_pow]
  rw [twoLevel _ _ (by omega),twoLevel _ _ (by omega),e]
  ring

private noncomputable def absF (n : ℕ) (x : ℝ) := ∑ i ∈ range n, |(i:ℝ)+1+x|
private theorem absStep (n : ℕ) (x : ℝ) :
    absF (n+2) x = |1+x|+absF n (x+1)+|(n:ℝ)+2+x| := by
  unfold absF
  rw [sum_range_succ,sum_range_succ']
  push_cast
  simp only [zero_add]
  have e : (∑ i ∈ range n, |(i:ℝ)+1+1+x|) = ∑ i ∈ range n, |(i:ℝ)+1+(x+1)| := by
    apply sum_congr rfl
    intro i _
    congr 1
    ring
  rw [e,show (n:ℝ)+1+1+x=n+2+x by ring]
  ring

theorem ex425 (n : ℕ) (x : ℝ) :
    ((n/2:ℕ):ℝ)*(((n+1)/2:ℕ):ℝ) ≤ ∑ i ∈ range n, |(i:ℝ)+1+x| := by
  change _ ≤ absF n x
  induction n using Nat.twoStepInduction generalizing x with
  | zero => simp [absF]
  | one => simp [absF]
  | more n ih _ =>
    rw [absStep]
    have e : (↑((n+2)/2:ℕ):ℝ)=↑(n/2:ℕ)+1 := by exact_mod_cast (show (n+2)/2=n/2+1 by omega)
    have f : (↑((n+2+1)/2:ℕ):ℝ)=↑((n+1)/2:ℕ)+1 := by exact_mod_cast (show (n+2+1)/2=(n+1)/2+1 by omega)
    have g : (↑(n/2:ℕ):ℝ)+↑((n+1)/2:ℕ)=n := by exact_mod_cast (show n/2+(n+1)/2=n by omega)
    rw [e,f]
    linarith [ih (x+1), neg_le_abs (1+x),le_abs_self ((n:ℝ)+2+x)]

theorem ex425_eq (n : ℕ) :
    ∑ i ∈ range n, |(i:ℝ)+1-((n:ℝ)+1)/2| = ((n/2:ℕ):ℝ)*(((n+1)/2:ℕ):ℝ) := by
  simp_rw [sub_eq_add_neg]
  change absF n (-(((n:ℝ)+1)/2)) = _
  induction n using Nat.twoStepInduction with
  | zero => simp [absF]
  | one => norm_num [absF]
  | more n ih _ =>
    rw [absStep]
    have e : (↑((n+2)/2:ℕ):ℝ)=↑(n/2:ℕ)+1 := by exact_mod_cast (show (n+2)/2=n/2+1 by omega)
    have f : (↑((n+2+1)/2:ℕ):ℝ)=↑((n+1)/2:ℕ)+1 := by exact_mod_cast (show (n+2+1)/2=(n+1)/2+1 by omega)
    have g : (↑(n/2:ℕ):ℝ)+↑((n+1)/2:ℕ)=n := by exact_mod_cast (show n/2+(n+1)/2=n by omega)
    rw [e,f]
    push_cast
    rw [show -(((n:ℝ)+2+1)/2)+1 = -(((n:ℝ)+1)/2) by ring,ih,
      abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 + -(((n:ℝ)+2+1)/2) ≤ 0),
      abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n] : 0 ≤ (n:ℝ)+2 + -(((n:ℝ)+2+1)/2))]
    linarith



theorem ex426 (n : ℕ) (x : ℕ → ℝ) (h : ∀ i, 0≤x i ∧ x i≤2)
    (hs : ∑ i ∈ range n, x i = n) :
    ∑ i ∈ range n,(x i)^2 ≤ 2*(n:ℝ)-↑(n%2:ℕ) := by
  have g := cubeCap (range n) (fun i => x i/2) (fun i => by constructor <;> linarith [h i]) (↑(n/2:ℕ))
  simp only [div_pow,←sum_div,hs,Int.cast_natCast] at g
  have e : (n:ℝ) = 2*↑(n/2:ℕ)+↑(n%2:ℕ) := by exact_mod_cast (show n=2*(n/2)+n%2 by omega)
  have f : (↑(n%2:ℕ):ℝ)^2=↑(n%2:ℕ) := by
    rcases (show n%2=0 ∨ n%2=1 by omega) with u|u <;> simp [u]
  have j : (n:ℝ)/2-↑(n/2:ℕ)=↑(n%2:ℕ)/2 := by linarith
  rw [j,div_pow,f] at g
  linarith

private theorem balanced (m : ℕ) :
    ∃ x : ℕ → ℝ, (∀ i, 0≤x i ∧ x i≤2) ∧
      (∑ i ∈ range (2*m),x i)=2*(m:ℝ) ∧ (∑ i ∈ range (2*m),(x i)^2)=4*(m:ℝ) := by
  refine ⟨fun i => if i<m then 2 else 0,fun i => by dsimp; split <;> norm_num,?_⟩
  simp only [ite_pow]
  rw [twoLevel _ _ (by omega),twoLevel _ _ (by omega)]
  constructor <;> ring

theorem ex426_eq (n : ℕ) :
    ∃ x : ℕ → ℝ, (∀ i, 0≤x i ∧ x i≤2) ∧
      (∑ i ∈ range n,x i)=n ∧ (∑ i ∈ range n,(x i)^2)=2*(n:ℝ)-↑(n%2:ℕ) := by
  obtain ⟨x,hx,hs,ht⟩ := balanced (n/2)
  rcases (show n%2=0 ∨ n%2=1 by omega) with h|h
  · have e : 2*(n/2)=n := by omega
    rw [e] at hs ht
    have g : 2*(↑(n/2:ℕ):ℝ)=n := by exact_mod_cast e
    refine ⟨x,hx,by linarith,?_⟩
    rw [h,Nat.cast_zero]
    linarith
  · let m := n/2
    let y := fun i => if i=2*m then (1:ℝ) else x i
    have e : n=2*m+1 := by unfold m; omega
    have j (f : ℝ → ℝ) : ∑ i ∈ range n,f (y i) = (∑ i ∈ range (2*m),f (x i))+f 1 := by
      rw [e,sum_range_succ]
      congr 1
      · apply sum_congr rfl
        intro i hi
        simp [y,(mem_range.mp hi).ne]
      · simp [y]
    refine ⟨y,fun i => by unfold y; split; norm_num; exact hx i,?_⟩
    have g : (n:ℝ)=2*m+1 := by exact_mod_cast e
    change (∑ i ∈ range (2*m),x i)=2*(m:ℝ) at hs
    change (∑ i ∈ range (2*m),(x i)^2)=4*(m:ℝ) at ht
    have h₁ := j (fun t => t)
    have h₂ := j (fun t => t^2)
    rw [h,Nat.cast_one]
    constructor <;> linarith

theorem ex427 (a b c : ℝ) (ha : 0≤a ∧ a≤2) (hb : 0≤b ∧ b≤2) (hc : 0≤c ∧ c≤2)
    (hs : a+b+c=5) : a^2+b^2+c^2 ≤ 9 := by
  have g : 0≤(2-a)*(2-b)+(2-b)*(2-c)+(2-c)*(2-a) := by
    have u := sub_nonneg.mpr ha.2
    have v := sub_nonneg.mpr hb.2
    have w := sub_nonneg.mpr hc.2
    positivity
  linarith [congrArg (fun x : ℝ => x^2) hs]

theorem ex428 (a : ℕ → ℝ) (ha : ∀ i, -1≤a i ∧ a i≤1)
    (hs : ∑ i ∈ range 2007, a i = 0) :
    ∑ i ∈ range 2007, (a i)^2 ≤ 2006 := by
  have g := ex426 2007 (fun i => a i+1) (fun i => by dsimp; constructor <;> linarith [ha i])
    (by rw [sum_add_distrib,hs,sum_const,card_range]; norm_num)
  simp_rw [add_sq,mul_one] at g
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,hs,sum_const,card_range,nsmul_eq_mul] at g
  norm_num at g
  linarith


private theorem cubeMono : StrictMono (fun x : ℝ => x^3) :=
  Odd.strictMono_pow (show Odd 3 from ⟨1,rfl⟩)

private theorem croot (x : ℝ) (h : 0≤x) : ∃ t : ℝ, 0≤t ∧ t^3=x := by
  exact ⟨x ^ ((↑(3:ℕ):ℝ)⁻¹), by positivity, Real.rpow_inv_natCast_pow h (by norm_num)⟩

private theorem reduce429 (s : Finset ℕ) (a : ℕ → ℝ) (h : ∀ i ∈ s, -1≤a i ∧ a i≤1)
    (hs : 0 ≤ ∑ i ∈ s,(a i)^3) :
    ∃ k : ℕ, (∑ i ∈ s,(a i)^3)+k ≤ (s.card:ℝ)-k ∧
      ((∑ i ∈ s,a i)+k)^3 ≤ ((s.card:ℝ)-k)^2*((∑ i ∈ s,(a i)^3)+k) := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases hn : ∀ i ∈ s, 0≤a i
    · refine ⟨0,?_⟩
      simp only [Nat.cast_zero,add_zero,sub_zero]
      constructor
      · have g := sum_le_sum (s := s) (f := fun i => (a i)^3) (g := fun _ => (1:ℝ))
          (fun i hi => pow_le_one₀ (hn i hi) (h i hi).2)
        simpa using g
      rcases s.eq_empty_or_nonempty with e|he
      · simp [e]
      have hp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr he
      let t := (∑ i ∈ s,a i)/(s.card:ℝ)
      have ht : 0 ≤ t := div_nonneg (sum_nonneg hn) hp.le
      have g : ∑ i ∈ s, (3*t^2*a i-2*t^3) ≤ ∑ i ∈ s,(a i)^3 := by
        apply sum_le_sum
        intro i hi
        linarith only [mul_nonneg (sq_nonneg (a i-t)) (show 0≤a i+2*t by linarith [hn i hi])]
      rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at g
      have e : ∑ i ∈ s,a i = s.card*t := by unfold t; rw [mul_div_cancel₀ _ hp.ne']
      rw [e] at g ⊢
      linear_combination (s.card:ℝ)^2 * g
    push_neg at hn
    obtain ⟨i,hi,hi'⟩ := hn
    obtain ⟨j,hj,hj'⟩ : ∃ j ∈ s, 0 ≤ (a j)^3 :=
      exists_le_of_sum_le (f := fun _ => (0:ℝ)) ⟨i,hi⟩ (by simpa using hs)
    have hj0 : 0≤a j := cubeMono.le_iff_le.mp (by simpa using hj')
    have hj₁ : j ∈ s.erase i := mem_erase.mpr ⟨show j≠i by intro e; subst j; linarith,hj⟩
    have pair : ∃ d : ℕ, d≤1 ∧ ∃ z : ℝ, 0≤z ∧ z≤1 ∧
        z^3=(a i)^3+(a j)^3+d ∧ a i+a j+d ≤ z := by
      have hh := h i hi
      have jj := h j hj
      rcases le_total 0 (a i+a j) with u|u
      · have h₀ : 0 ≤ (a i)^3+(a j)^3 := by
          have g := cubeMono.monotone (show -a i ≤ a j by linarith)
          try dsimp at g
          linarith
        obtain ⟨t,ht,et⟩ := croot _ h₀
        refine ⟨0,by decide,t,ht,cubeMono.le_iff_le.mp ?_,by simp [et],cubeMono.le_iff_le.mp ?_⟩
        · dsimp
          have g := cubeMono.monotone hi'.le
          have f := cubeMono.monotone jj.2
          try dsimp at g f
          linarith
        · simp only [Nat.cast_zero,add_zero]
          linarith only [et,mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hi'.le hj0) u]
      · have h₀ : 0 ≤ (a i)^3+(a j)^3+1 := by
          have g := cubeMono.monotone hh.1
          try dsimp at g
          linarith
        obtain ⟨t,ht,et⟩ := croot _ h₀
        refine ⟨1,by decide,t,ht,cubeMono.le_iff_le.mp ?_,by simp [et],cubeMono.le_iff_le.mp ?_⟩
        · dsimp
          have g := cubeMono.monotone (show a i ≤ -a j by linarith)
          try dsimp at g
          linarith
        · simp only [Nat.cast_one]
          linarith only [et,mul_nonpos_of_nonpos_of_nonneg u
            (mul_nonneg (show 0≤1+a i by linarith) (show 0≤1+a j by linarith))]
    obtain ⟨d,hd,z,hz,hz',ez,zz⟩ := pair
    let b := fun l => if l=j then z else a l
    have hb (l) (hl : l ∈ s.erase i) : -1≤b l ∧ b l≤1 := by
      unfold b
      split
      · exact ⟨by linarith,hz'⟩
      · exact h l (mem_of_mem_erase hl)
    have e (f : ℝ → ℝ) : (∑ l ∈ s.erase i,f (b l))+f (a i)+f (a j) =
        (∑ l ∈ s,f (a l))+f z := by
      rw [←sum_erase_add _ _ hi,←sum_erase_add _ _ hj₁,←sum_erase_add _ _ hj₁]
      have g : ∑ l ∈ (s.erase i).erase j, f (b l) = ∑ l ∈ (s.erase i).erase j, f (a l) := by
        apply sum_congr rfl
        intro l hl
        simp [b,(mem_erase.mp hl).1]
      rw [g,show b j=z by simp [b]]
      ring
    have et : ∑ l ∈ s.erase i,(b l)^3=(∑ l ∈ s,(a l)^3)+d := by linarith [e (fun t => t^3)]
    obtain ⟨k,u,v⟩ := ih _ (erase_ssubset hi) b hb (by rw [et]; positivity)
    rw [et] at u v
    have he : ((s.erase i).card:ℝ)=(s.card:ℝ)-1 := by
      rw [card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),Nat.cast_one]
    have hd' : (d:ℝ)≤1 := by exact_mod_cast hd
    refine ⟨k+d,?_⟩
    push_cast
    constructor
    · linarith
    apply le_trans _ (le_trans v _)
    · apply cubeMono.monotone
      linarith [e (fun t => t)]
    rw [show (∑ l ∈ s,(a l)^3)+d+k=(∑ l ∈ s,(a l)^3)+(k+d:ℝ) by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ _ _ 2 <;> linarith [Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) d]



noncomputable def peak (n k : ℕ) : ℝ :=
  ((k:ℝ)*((n:ℝ)-k)^2)^((↑(3:ℕ):ℝ)⁻¹) - k

private theorem peakData (n k : ℕ) (hn : 0<n) (hk : 2*k≤n) :
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ ((n:ℝ)-k)*t^3=k ∧ peak n k = ((n:ℝ)-k)*t - k := by
  have h : (k:ℝ) < n := by exact_mod_cast (show k<n by omega)
  have j : (k:ℝ) ≤ (n:ℝ)-k := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show k+k≤n by omega)
  have hp := sub_pos.mpr h
  obtain ⟨t,ht,e⟩ := croot ((k:ℝ)/(n-k)) (by positivity)
  have eq := (eq_div_iff hp.ne').mp e
  refine ⟨t,ht,cubeMono.le_iff_le.mp ?_,by linarith,?_⟩
  · dsimp
    rw [e,div_le_iff₀ hp]
    linarith
  · unfold peak
    congr 1
    apply cubeMono.injective
    dsimp only
    rw [Real.rpow_inv_natCast_pow (n := 3) (by positivity) (by norm_num)]
    linear_combination -((n:ℝ)-k)^2*eq

private theorem peakCompare (n i j : ℕ) (hn : 0<n) (hi : 2*i≤n) (hj : 2*j≤n)
    (h : (i≤j ∧ 9*j≤n) ∨ (j ≤ i ∧ n≤9*j)) : peak n i ≤ peak n j := by
  obtain ⟨x,hx,hx',ex,px⟩ := peakData n i hn hi
  obtain ⟨y,hy,hy',ey,py⟩ := peakData n j hn hj
  have pi : 0 < (n:ℝ)-i := sub_pos.mpr (by exact_mod_cast (show i<n by omega))
  have pj : 0 < (n:ℝ)-j := sub_pos.mpr (by exact_mod_cast (show j<n by omega))
  have f : x-x^2 ≤ y-y^2 := by
    rcases h with ⟨a,b⟩|⟨a,b⟩
    · have a' : (i:ℝ)≤j := by exact_mod_cast a
      have b' : 9*(j:ℝ)≤n := by exact_mod_cast b
      have p : x≤y := by
        apply cubeMono.le_iff_le.mp
        apply le_of_mul_le_mul_left _ pi
        dsimp
        nlinarith [mul_nonneg (sub_nonneg.mpr a') (pow_nonneg hy 3)]
      have q : y≤1/2 := by
        apply cubeMono.le_iff_le.mp
        apply le_of_mul_le_mul_left _ pj
        dsimp
        linarith
      nlinarith
    · have a' : (j:ℝ) ≤ i := by exact_mod_cast a
      have b' : (n:ℝ)≤9*j := by exact_mod_cast b
      have p : y≤x := by
        apply cubeMono.le_iff_le.mp
        apply le_of_mul_le_mul_left _ pj
        dsimp
        nlinarith [mul_nonneg (sub_nonneg.mpr a') (pow_nonneg hx 3)]
      have q : 1/2≤y := by
        apply cubeMono.le_iff_le.mp
        apply le_of_mul_le_mul_left _ pj
        dsimp
        linarith
      nlinarith
  have formula (k : ℕ) (z : ℝ) (e : ((n:ℝ)-k)*z^3=k) (p : peak n k=((n:ℝ)-k)*z-k) :
      peak n k = n*(z-z^2)/(1-(z-z^2)) := by
    rw [p,eq_div_iff (by nlinarith [sq_nonneg (2*z-1)])]
    linear_combination e
  rw [formula i x ex px,formula j y ey py,
    div_le_div_iff₀ (by nlinarith [sq_nonneg (2*x-1)]) (by nlinarith [sq_nonneg (2*y-1)])]
  linarith only [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α := ℝ) n)]

theorem ex429 (n : ℕ) (hn : 0<n) (a : ℕ → ℝ) (ha : ∀ i, -1≤a i ∧ a i≤1)
    (hs : ∑ i ∈ range n,(a i)^3=0) :
    ∑ i ∈ range n,a i ≤ max (peak n (n/9)) (peak n ((n+8)/9)) := by
  obtain ⟨k,hk,g⟩ := reduce429 (range n) a (fun i _ => ha i) hs.ge
  rw [card_range,hs,zero_add] at hk g
  have h : 2*k≤n := by
    rw [two_mul]
    exact_mod_cast (le_sub_iff_add_le.mp hk)
  have j : ∑ i ∈ range n,a i ≤ peak n k := by
    unfold peak
    rw [le_sub_iff_add_le]
    apply cubeMono.le_iff_le.mp
    dsimp only
    rw [Real.rpow_inv_natCast_pow (n := 3) (by positivity) (by norm_num)]
    linarith
  rcases le_total (9*k) n with u|u
  · exact j.trans ((peakCompare n k (n/9) hn h (by omega) (Or.inl (by constructor <;> omega))).trans (le_max_left _ _))
  · exact j.trans ((peakCompare n k ((n+8)/9) hn h (by omega) (Or.inr (by constructor <;> omega))).trans (le_max_right _ _))

theorem ex429_eq (n : ℕ) (hn : 0<n) :
    ∃ a : ℕ → ℝ, (∀ i, -1≤a i ∧ a i≤1) ∧ (∑ i ∈ range n,(a i)^3)=0 ∧
      (∑ i ∈ range n,a i)=max (peak n (n/9)) (peak n ((n+8)/9)) := by
  by_cases u : n=1
  · subst n
    refine ⟨fun _ => 0,fun _ => by norm_num,by simp,?_⟩
    norm_num [peak,Real.zero_rpow]
  have aux (k : ℕ) (h : 2*k≤n) :
      ∃ a : ℕ → ℝ, (∀ i, -1≤a i ∧ a i≤1) ∧ (∑ i ∈ range n,(a i)^3)=0 ∧
        (∑ i ∈ range n,a i)=peak n k := by
    obtain ⟨t,ht,ht',e,p⟩ := peakData n k hn h
    refine ⟨fun i => if i<k then -1 else t,fun i => by dsimp; split <;> constructor <;> linarith,?_⟩
    simp only [ite_pow]
    rw [twoLevel _ _ (by omega),twoLevel _ _ (by omega)]
    constructor <;> linarith
  rcases le_total (peak n (n/9)) (peak n ((n+8)/9)) with h|h
  · rw [max_eq_right h]
    exact aux _ (by omega)
  · rw [max_eq_left h]
    exact aux _ (by omega)




end VolOneA

#print axioms VolOneA.ex421
#print axioms VolOneA.ex422
#print axioms VolOneA.ex423
#print axioms VolOneA.ex423_eq
#print axioms VolOneA.ex424
#print axioms VolOneA.ex424_eq
#print axioms VolOneA.ex425
#print axioms VolOneA.ex425_eq
#print axioms VolOneA.ex426
#print axioms VolOneA.ex426_eq
#print axioms VolOneA.ex427
#print axioms VolOneA.ex428
#print axioms VolOneA.ex429
#print axioms VolOneA.ex429_eq
