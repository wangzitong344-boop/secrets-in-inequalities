import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace Rev
noncomputable def K : ℝ := 9*(3+2*√3)/8
private def H (a b c k : ℝ) :=
  3*(a+b+c)^2*(8*(a^3+b^3+c^3)-3*((a+b)*(b+c)*(c+a))) -
  8*k*((a+b)*(b+c)*(c+a))*((a+b+c)^2-3*(a*b+b*c+c*a))
private theorem equivH (a b c k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    (3/8+k/3 ≤ (a^3+b^3+c^3)/((a+b)*(b+c)*(c+a))+k*(a*b+b*c+c*a)/(a+b+c)^2) ↔ 0 ≤ H a b c k := by
  have hs : 0<a+b+c := by linarith
  unfold H
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith only [h]
private theorem base (t c : ℝ) :
    H t t c K = 2*(t-c)^2*(2*c-(√3-1)*t)^2*(3*c+(6-3*√3/2)*t) := by
  unfold H K
  linear_combination 3*(t-c)^2*t^2*(-6*c+√3*t-6*t) * (Real.sq_sqrt (by norm_num : (0:ℝ)≤3))
private theorem side (a b c : ℝ) (hc : 0≤c) (ha : c≤a) (hb : c≤b) : 0≤H a b c K := by
  let t := (a+b)/2
  let r := (a-b)/2
  have ht : 0≤t := by dsimp [t];linarith
  have hp : 0≤t-c := by dsimp [t];linarith
  have eq := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have k1 : 0≤K := by unfold K; positivity
  have k2 : 0≤15/2-K := by unfold K; nlinarith
  have g : 0 ≤ H t t c K := by
    rw [base]
    have l : 0≤6-3*√3/2 := by nlinarith
    positivity
  have s : 0 ≤ 2*r^2*t*(9*c^2+252*c*(t-c)+204*(t-c)^2+
      16*(15/2-K)*(c^2+4*c*t+t^2)+24*K*r^2) := by positivity
  rw [show H a b c K = H (t+r) (t-r) c K by dsimp [t,r]; ring_nf]
  unfold H at *
  linarith only [s,g]
theorem q17 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hab : 0<a+b) (hbc : 0<b+c) (hca : 0<c+a) :
    3/8+K/3 ≤ (a^3+b^3+c^3)/((a+b)*(b+c)*(c+a))+K*(a*b+b*c+c*a)/(a+b+c)^2 := by
  apply (equivH a b c K ha hb hc hab hbc hca).mpr
  rcases le_total c a with h|h
  · rcases le_total c b with l|l
    · exact side a b c hc h l
    rw [show H a b c K=H c a b K by unfold H;ring]
    exact side c a b hb l (l.trans h)
  rcases le_total a b with l|l
  · rw [show H a b c K=H b c a K by unfold H;ring]
    exact side b c a ha l h
  rw [show H a b c K=H c a b K by unfold H;ring]
  exact side c a b hb (l.trans h) l
theorem q17best (k : ℝ) (all : ∀ a b c : ℝ, 0≤a → 0≤b → 0≤c → 0<a+b → 0<b+c → 0<c+a →
    3/8+k/3 ≤ (a^3+b^3+c^3)/((a+b)*(b+c)*(c+a))+k*(a*b+b*c+c*a)/(a+b+c)^2) : k ≤ K := by
  let t := (√3-1)/2
  have eq := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have ht : 0<t := by dsimp [t]; nlinarith [Real.sqrt_nonneg 3]
  have hu : 0<1-t := by dsimp [t];nlinarith
  have g := (equivH 1 1 t k zero_le_one zero_le_one ht.le (by norm_num) (by positivity) (by positivity)).mp
    (all 1 1 t zero_le_one zero_le_one ht.le (by norm_num) (by positivity) (by positivity))
  have v : H 1 1 t K=0 := by
    rw [base,show 2*t-(√3-1)*1=0 by dsimp [t]; ring]
    ring
  apply le_of_mul_le_mul_left _ (show 0 < (1+t)^2*(1-t)^2 by positivity)
  unfold H at *
  linarith only [v,g]
end Rev

#print axioms Rev.q17
#print axioms Rev.q17best
