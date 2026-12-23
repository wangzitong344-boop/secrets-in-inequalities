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
namespace V2AA
private theorem disc (m b u : ℝ) (hm : 0<m) (hb : 0<b) (hu : 0≤u) (hw : u≤m^2) :
    0≤27*b*u^2 + 2*m*(b + m)^2*(2*b - m)^2 + u*(2*b - m)*(8*b^2 + 19*b*m + 2*m^2) := by
  rcases le_total m (2*b) with h|h
  · have k := sub_nonneg.mpr h
    positivity
  rcases le_total m (24*b) with k|k
  · have d : 0≤ -64*b^4 - 88*b^3*m +39*b^2*m^2+44*b*m^3 := by
      obtain ⟨x,hx,e⟩ : ∃ x : ℝ, 0≤x ∧ m=2*b+x := ⟨m-2*b,by linarith,by ring⟩
      rw [e]
      ring_nf
      positivity
    have t : 0≤ -64*b^4-88*b^3*m+39*b^2*m^2+140*b*m^3-4*m^4 := by
      linarith only [d, mul_nonneg (sub_nonneg.mpr k) (pow_nonneg hm.le 3)]
    apply nonneg_of_mul_nonneg_right _ (show 0<108*b by positivity)
    linarith only [mul_nonneg (sq_nonneg (2*b-m)) t,
      sq_nonneg (54*b*u+(2*b-m)*(8*b^2 + 19*b*m + 2*m^2))]
  obtain ⟨x,hx,e⟩ : ∃ x : ℝ, 0≤x ∧ m=24*b+x := ⟨m-24*b,by linarith,by ring⟩
  obtain ⟨w,hy,f⟩ : ∃ w : ℝ, 0≤w ∧ u=m^2-w := ⟨m^2-u,by linarith,by ring⟩
  rw [f,e]
  ring_nf
  positivity
private theorem pair (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    9+27/2*(a-c)^2/(a+b+c)^2 ≤ (a+b+c)*(1/a+1/b+1/c) := by
  have h := disc (a+c) b ((a-c)^2) (by positivity) hb (sq_nonneg _) (by nlinarith [mul_pos ha hc])
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]
theorem q19 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    9+27/2*max ((a-b)^2) (max ((b-c)^2) ((c-a)^2))/(a+b+c)^2 ≤ (a+b+c)*(1/a+1/b+1/c) := by
  rcases max_choice ((a-b)^2) (max ((b-c)^2) ((c-a)^2)) with e|e
  · rw [e]
    convert pair a c b ha hc hb using 1 <;> ring
  rw [e]
  rcases max_choice ((b-c)^2) ((c-a)^2) with f|f
  · rw [f]
    convert pair b a c hb ha hc using 1 <;> ring
  rw [f, sub_sq_comm]
  exact pair a b c ha hb hc
theorem q19_best (k : ℝ) (hk : 27/2<k) : ∃ a b c : ℝ, 0<a ∧ 0<b ∧ 0<c ∧
    (a+b+c)*(1/a+1/b+1/c) < 9+k*max ((a-b)^2) (max ((b-c)^2) ((c-a)^2))/(a+b+c)^2 := by
  have h : 0<k := by linarith
  have e : 0<(2*k-27)/(4*k) := div_pos (by linarith) (by positivity)
  let t := √((2*k-27)/(4*k))
  have ht : 0<t := by unfold t; positivity
  have hs : t^2=(2*k-27)/(4*k) := sq_sqrt e.le
  have he : t^2*(4*k)=2*k-27 := (eq_div_iff (by positivity)).mp hs
  have l : t^2<1 := by rw [hs,div_lt_iff₀ (by positivity)]; linarith
  have hp : 0<1+t := by positivity
  have hn : 0<1-t := by nlinarith only [l]
  refine ⟨1+t,1,1-t,hp,by norm_num,hn,?_⟩
  rw [max_eq_right (show (1-(1-t))^2 ≤ ((1-t)-(1+t))^2 by nlinarith [sq_nonneg t]),
      max_eq_right (show ((1+t)-1)^2 ≤ ((1-t)-(1+t))^2 by nlinarith [sq_nonneg t]),
      show 1+t+1+(1-t)=3 by ring]
  field_simp
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [congrArg (fun x : ℝ => x*t^2) he, mul_pos (show 0<2*k-27 by linarith) (pow_pos ht 2)]
end V2AA

#print axioms V2AA.q19
#print axioms V2AA.q19_best
