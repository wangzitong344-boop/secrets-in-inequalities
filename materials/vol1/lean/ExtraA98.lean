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

namespace Note159
set_option maxHeartbeats 15000000
theorem core (u r t : ℝ) (hu : 1≤u) (hr : r^2≤1) :
    8*u^4*(u^4*(1+6*r^2+r^4)+(1+6*t^2+t^4)) ≤
      (u^3+1+ (u^3*(r-t)^2+(r+t)^2))^4 := by
  let C := u^3+1
  let D := u^3*(r-t)^2+(r+t)^2
  let v := r^2+t^2
  let A := u^6-1
  let B := 4*u^3+5
  let a := 4*C^4-48*u^8-8*(u^8-u^6)+2*A*B
  let b := 4*C^4-48*u^4+2*A*B
  let z := 4*C^3*(u^3-1)
  have hu' : 0<u := by linarith
  have hj : 1≤u^3 := one_le_pow₀ hu
  have hv : 0≤v := by unfold v;positivity
  have hd : 2*v≤D := by
    unfold D v
    nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sq_nonneg (r-t))]
  have hc : 0<C := by unfold C;positivity
  have hd' : 0≤D := by linarith
  have p : 0<a ∧ 0≤a*b-z^2 ∧ 0≤C^4-8*u^4*(u^4+1)-A^2 ∧ 0≤24*C^2-8*u^6-B^2 := by
    dsimp [a,b,z,C,A,B]
    obtain ⟨x,hx,hxe⟩ := (show ∃ x : ℝ, 0≤x ∧ u=1+x from ⟨u-1, by linarith, by ring⟩)
    rw [hxe]
    constructor
    · ring_nf; positivity
    constructor
    · ring_nf; positivity
    constructor <;> ring_nf <;> positivity
  obtain ⟨pa,pz,pc,pb⟩ := p
  have mat : 0≤a*r^2+b*t^2-2*z*r*t := by
    apply nonneg_of_mul_nonneg_right _ pa
    nlinarith only [sq_nonneg (a*r-z*t),mul_nonneg pz (sq_nonneg t)]
  have hs : 0≤(u^8-u^6)*(r^2-r^4) :=
    mul_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ hu (by decide))) (by nlinarith [sq_nonneg r])
  have ht : 0≤u^6*v^2-u^6*r^4-u^4*t^4 := by
    unfold v
    nlinarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_right₀ hu (show (4:ℕ)≤6 by decide))) (show 0≤t^4 by positivity),
      show 0≤u^6*r^2*t^2 by positivity]
  have h1 : 0≤(C+D)^4-(C^4+4*C^3*D+24*C^2*v^2) := by
    nlinarith only [show 0≤4*C*D^3+D^4 by positivity,
      mul_nonneg (sq_nonneg C) (show 0≤D^2-4*v^2 by nlinarith)]
  have h2 : 0≤C^4+4*C^3*D+24*C^2*v^2-8*u^4*(u^4*(1+6*r^2+r^4)+(1+6*t^2+t^4)) := by
    have hp := mul_nonneg pb (sq_nonneg v)
    have he := sq_nonneg (A-B*v)
    dsimp [a,b,z,C,A,B,D,v] at mat hp he pc ht ⊢
    linear_combination mat + hp + he + pc + 8*ht + 8*hs
  change _≤(C+D)^4
  linarith only [h1,h2]



theorem pair (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    (a+c)^2/(b+d)*(1+((a-c)/(a+c)-(b-d)/(b+d))^2) ≤ a^2/b+c^2/d := by
  apply sub_nonneg.mp
  have e : a^2/b+c^2/d-(a+c)^2/(b+d)*(1+((a-c)/(a+c)-(b-d)/(b+d))^2) =
      (a*d-b*c)^2*(b-d)^2/(b*d*(b+d)^3) := by field_simp;ring
  rw [e]; positivity
theorem quart (a c : ℝ) (ha : 0<a) (hc : 0<c) :
    8*(a^4+c^4)=(a+c)^4*(1+6*((a-c)/(a+c))^2+((a-c)/(a+c))^4) := by
  field_simp;ring
theorem order (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (ho : b+d≤a+c) :
    64*(a^4+b^4+c^4+d^4) ≤ (a^2/b+b^2/c+c^2/d+d^2/a)^4 := by
  let r := (a-c)/(a+c)
  let t := (b-d)/(b+d)
  let u := (a+c)/(b+d)
  have hu : 1≤u := (one_le_div (by positivity : 0<b+d)).mpr ho
  have hu' : 0<u := by linarith
  have hr : r^2≤1 := by
    unfold r
    rw [div_pow,div_le_one (by positivity)]
    nlinarith
  have h1 := pair a b c d ha hb hc hd
  have h2 := pair b c d a hb hc hd ha
  rw [add_comm c a,show (c-a)/(a+c) = -r by unfold r;ring] at h2
  change (a+c)^2/(b+d)*(1+(r-t)^2)≤_ at h1
  change (b+d)^2/(a+c)*(1+(t- -r)^2)≤_ at h2
  have e : a+c = u*(b+d) := by unfold u;field_simp
  have hs : (b+d)/u*(u^3+1+(u^3*(r-t)^2+(r+t)^2)) ≤ a^2/b+b^2/c+c^2/d+d^2/a := by
    rw [e] at h1 h2
    refine le_trans (le_of_eq ?_) (show (u*(b+d))^2/(b+d)*(1+(r-t)^2)+(b+d)^2/(u*(b+d))*(1+(t- -r)^2) ≤ _ from ?_)
    · field_simp;ring
    · linarith only [h1,h2]
  have g := mul_le_mul_of_nonneg_left (core u r t hu hr) (show 0≤((b+d)/u)^4 by positivity)
  have j := pow_le_pow_left₀ (show 0≤(b+d)/u*(u^3+1+(u^3*(r-t)^2+(r+t)^2)) by positivity) hs 4
  rw [mul_pow] at j
  have v := g.trans j
  have k := quart a c ha hc
  have l := quart b d hb hd
  change 8*(a^4+c^4)=(a+c)^4*(1+6*r^2+r^4) at k
  change 8*(b^4+d^4)=(b+d)^4*(1+6*t^2+t^4) at l
  rw [e] at k
  refine le_trans (le_of_eq ?_) v
  rw [show 64*(a^4+b^4+c^4+d^4) = 8*(8*(a^4+c^4)+8*(b^4+d^4)) by ring,k,l]
  field_simp;ring
end Note159
theorem p159_note (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    2*Real.sqrt 2*Real.sqrt (Real.sqrt (a^4+b^4+c^4+d^4)) ≤ a^2/b+b^2/c+c^2/d+d^2/a := by
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  
  rw [pow_mul _ 2 2,mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity),mul_pow,
    Real.sq_sqrt (by positivity)]
  rcases le_total (b+d) (a+c) with h|h
  · convert Note159.order a b c d ha hb hc hd h using 1 <;> ring
  · convert Note159.order b c d a hb hc hd ha (by linarith) using 1 <;> ring
end VolOneA

#print axioms VolOneA.Note159.core
#print axioms VolOneA.Note159.pair
#print axioms VolOneA.Note159.quart
#print axioms VolOneA.Note159.order
#print axioms VolOneA.p159_note
