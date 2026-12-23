import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 10000000
namespace PartD90

private theorem t90 (x : ℝ) (hx : x≤5/2) :
    (2:ℝ)/3*(x-1) ≤ log ((2+x^2)/3) := by
  let t := 2/3*(x-1)
  have q : (2+x^2)/3=1+t+3/4*t^2 := by unfold t; ring
  apply (le_log_iff_exp_le (by positivity)).mpr
  change exp t ≤ _
  rcases le_total 0 t with h|h
  · have l : t≤1 := by unfold t; linarith
    have p := Real.exp_bound' h l (by decide : 0<4)
    norm_num [sum_range_succ,Nat.factorial] at p
    linarith only [q,p,show 0≤t^2 by positivity,
      mul_nonneg (sq_nonneg t) (sub_nonneg.mpr l),
      mul_nonneg (show 0≤t^3 by positivity) (sub_nonneg.mpr l)]
  have g := Real.sum_le_exp_of_nonneg (neg_nonneg.mpr h) 3
  norm_num [sum_range_succ,Nat.factorial] at g
  apply le_of_mul_le_mul_right _ (exp_pos (-t))
  rw [← exp_add,add_neg_cancel,exp_zero]
  have r := mul_le_mul_of_nonneg_left g (show 0≤(2+x^2)/3 by positivity)
  rw [q] at r ⊢
  linarith only [r,sq_nonneg t,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) h,show 0≤t^4 by positivity]

private theorem big90 (x y z w : ℝ) (p : 5/2≤x) (h : x+y+z+w=4) :
    81≤(2+x^2)*(2+y^2)*(2+z^2)*(2+w^2) := by
  have a : 8+4/3*(4-x)^2 ≤ (2+y^2)*(2+z^2)*(2+w^2) := by
    rw [show 4-x=y+z+w by linarith]
    linarith only [sq_nonneg (y-z),sq_nonneg (z-w),sq_nonneg (w-y),
      sq_nonneg (y*z),sq_nonneg (z*w),sq_nonneg (w*y),sq_nonneg (y*z*w)]
  rw [mul_assoc (2+x^2),mul_assoc (2+x^2)]
  apply le_trans _ (mul_le_mul_of_nonneg_left a (by positivity))
  obtain ⟨d,hd,e⟩ := exists_nonneg_add_of_le p
  rw [← e]
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem q90_base (a b c d : ℝ) (_ha : 0≤a) (_hb : 0≤b) (_hc : 0≤c) (_hd : 0≤d)
    (h : a+b+c+d=4) : 81≤(2+a^2)*(2+b^2)*(2+c^2)*(2+d^2) := by
  rcases le_total a (5/2) with p|p
  case inr => exact big90 a b c d p h
  rcases le_total b (5/2) with q|q
  case inr => linarith only [big90 b a c d q (by linarith)]
  rcases le_total c (5/2) with r|r
  case inr => linarith only [big90 c a b d r (by linarith)]
  rcases le_total d (5/2) with t|t
  case inr => linarith only [big90 d a b c t (by linarith)]
  have u : 1≤((2+a^2)/3)*((2+b^2)/3)*((2+c^2)/3)*((2+d^2)/3) := by
    apply (log_le_log_iff (by norm_num) (by positivity)).mp
    rw [log_one,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    linarith only [t90 a p,t90 b q,t90 c r,t90 d t,h]
  linarith only [u]
private theorem step90 (x k : ℝ) (hk : 2≤k) :
    ((2+x^2)/3)^(3/(k+1))≤(k+x^2)/(k+1) := by
  have h : 0<k+1 := by linarith
  have e := Real.geom_mean_le_arith_mean2_weighted
    (show 0≤3/(k+1) by positivity) (show 0≤(k-2)/(k+1) by exact div_nonneg (by linarith) h.le)
    (show 0≤(2+x^2)/3 by positivity) (show (0:ℝ)≤1 by norm_num)
    (by field_simp; ring)
  rw [one_rpow,mul_one,mul_one] at e
  convert e using 1
  ring

theorem transferK (a b c d k : ℝ) (hk : 2≤k)
    (h : 81≤(2+a^2)*(2+b^2)*(2+c^2)*(2+d^2)) :
    (k+1)^4≤(k+a^2)*(k+b^2)*(k+c^2)*(k+d^2) := by
  have w : 0<k := by linarith
  have m := mul_le_mul (mul_le_mul (mul_le_mul (step90 a k hk)
    (step90 b k hk) (by positivity) (by positivity)) (step90 c k hk)
    (by positivity) (by positivity)) (step90 d k hk) (by positivity) (by positivity)
  rw [← mul_rpow (by positivity) (by positivity),← mul_rpow (by positivity) (by positivity),
    ← mul_rpow (by positivity) (by positivity)] at m
  simp only [div_mul_div_comm] at m
  have q : (k+1)*(k+1)*(k+1)*(k+1)=(k+1)^4 := by ring
  rw [q] at m
  have h' : 1≤(2+a^2)*(2+b^2)*(2+c^2)*(2+d^2)/(3*3*3*3) := by linarith only [h]
  have v := le_trans (Real.one_le_rpow h' (show (0:ℝ)≤3/(k+1) by positivity)) m
  exact (one_le_div (by positivity)).mp v
private theorem lifting (x k : ℝ) (hx : 0≤x) (hk : 2≤k) (n : ℕ) (hn : 2≤n) :
    ((k+x^2)/(k+1))^((n:ℝ)/2) ≤ (k+x^n)/(k+1) := by
  have p : 0<k := by linarith
  have q : 1≤(n:ℝ)/2 := by have : (2:ℝ)≤n := by exact_mod_cast hn
                           linarith
  have l := (convexOn_rpow q).2 (show (1:ℝ)∈Set.Ici 0 by simp)
    (show x^2∈Set.Ici (0:ℝ) from sq_nonneg x) (show 0≤k/(k+1) by positivity)
    (show 0≤1/(k+1) by positivity) (by field_simp)
  simp only [smul_eq_mul,mul_one,one_rpow] at l
  rw [← Real.rpow_two,← Real.rpow_mul hx,show (2:ℝ)*(n/2)=n by ring,rpow_natCast] at l
  convert l using 1
  · congr 1; field_simp
  · ring

theorem transfer90 (a b c d k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hk : 2≤k) (n : ℕ) (hn : 2≤n)
    (h : (k+1)^4≤(k+a^2)*(k+b^2)*(k+c^2)*(k+d^2)) :
    (k+1)^4≤(k+a^n)*(k+b^n)*(k+c^n)*(k+d^n) := by
  have p : 0<k := by linarith
  have m := mul_le_mul (mul_le_mul (mul_le_mul (lifting a k ha hk n hn)
      (lifting b k hb hk n hn) (by positivity) (by positivity))
      (lifting c k hc hk n hn) (by positivity) (by positivity))
      (lifting d k hd hk n hn) (by positivity) (by positivity)
  rw [← mul_rpow (by positivity) (by positivity),← mul_rpow (by positivity) (by positivity),
    ← mul_rpow (by positivity) (by positivity)] at m
  simp only [div_mul_div_comm] at m
  have q : (k+1)*(k+1)*(k+1)*(k+1)=(k+1)^4 := by ring
  rw [q] at m
  have v := le_trans (Real.one_le_rpow (one_le_div (by positivity) |>.mpr h)
    (show (0:ℝ)≤n/2 by positivity)) m
  exact (one_le_div (by positivity)).mp v


theorem q90 (a b c d k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (h : a+b+c+d=4) (hk : 2≤k) (n : ℕ) (hn : 2≤n) :
    (k+1)^4 ≤ (k+a^n)*(k+b^n)*(k+c^n)*(k+d^n) :=
  transfer90 a b c d k ha hb hc hd hk n hn
    (transferK a b c d k hk (q90_base a b c d ha hb hc hd h))

end PartD90

#print axioms PartD90.q90_base
#print axioms PartD90.transferK
#print axioms PartD90.transfer90
#print axioms PartD90.q90
