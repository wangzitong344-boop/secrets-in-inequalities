import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 30000000
set_option maxRecDepth 8000
open Finset
namespace VolOneA

private theorem q76p (S p q t : ℝ) (hp : 0<p) (hq : 0<q) (ht : 0<t) (he : p+q+t=S) :
    ((S+t)/(S-t))^2 ≤ (S-p)/p * ((S-q)/q) := by
  have hs : 0 < S := by linarith
  have hr : 0 < S-t := by linarith
  rw [div_pow,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  subst S
  linarith only [show 0 ≤ (p+q+t)*t*(p-q)^2 by positivity]

private def G76 (a b c d e : ℝ) :=
  let S := a+b+c+d+e
  32*((S+a)*(S+b)*(S+c)*(S+d)*(S+e)) - 243*((S-a)*(S-b)*(S-c)*(S-d)*(S-e))

private theorem G76ord (a b c d e : ℝ) (ha : 0≤a) (h : a≤b) (i : b≤c) (j : c≤d) (k : d≤e) :
    0≤G76 a b c d e := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le h
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le i
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le j
  obtain ⟨w,hw,rfl⟩ := exists_nonneg_add_of_le k
  unfold G76
  ring_nf
  positivity


private theorem g76full (a b c d e : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (he : 0<e) :
    0 ≤ G76 a b c d e := by
  have sw0 (a b c d e : ℝ) : G76 a b c d e = G76 b a c d e := by
    unfold G76
    rw [show b+a+c+d+e = a+b+c+d+e by ring]
    simp only
    congr 2 <;> ac_rfl
  have sw1 (a b c d e : ℝ) : G76 a b c d e = G76 a c b d e := by
    unfold G76
    rw [show a+c+b+d+e = a+b+c+d+e by ring]
    simp only
    congr 2 <;> ac_rfl
  have sw2 (a b c d e : ℝ) : G76 a b c d e = G76 a b d c e := by
    unfold G76
    rw [show a+b+d+c+e = a+b+c+d+e by ring]
    simp only
    congr 2 <;> ac_rfl
  have sw3 (a b c d e : ℝ) : G76 a b c d e = G76 a b c e d := by
    unfold G76
    rw [show a+b+c+e+d = a+b+c+d+e by ring]
    simp only
    congr 2 <;> ac_rfl
  have aux1 (a b c d e : ℝ) (h0 : 0<a) (h1 : 0<b) (h2 : 0<c) (h3 : 0<d) (h4 : 0<e) (h5 : c≤d) (h6 : d≤e) (h7 : b≤c) (h8 : a≤c) : 0 ≤ G76 a b c d e := by
    rcases le_total a b with H | H
    · apply G76ord <;> linarith
    · rw [sw0]
      apply G76ord <;> linarith
  have aux2 (a b c d e : ℝ) (h0 : 0<a) (h1 : 0<b) (h2 : 0<c) (h3 : 0<d) (h4 : 0<e) (h5 : b≤c) (h6 : d≤e) (h7 : a≤d) (h8 : b≤d) (h9 : c≤d) (h10 : a≤c) : 0 ≤ G76 a b c d e := by
    rcases le_total a b with H | H
    · apply aux1 <;> linarith
    · rw [sw0]
      apply aux1 <;> linarith
  have aux3 (a b c d e : ℝ) (h0 : 0<a) (h1 : 0<b) (h2 : 0<c) (h3 : 0<d) (h4 : 0<e) (h5 : a≤b) (h6 : d≤e) (h7 : c≤d) (h8 : b≤d) : 0 ≤ G76 a b c d e := by
    rcases le_total b c with H | H
    · apply aux2 <;> linarith
    · rw [sw1]
      apply aux2 <;> linarith
  have aux4 (a b c d e : ℝ) (h0 : 0<a) (h1 : 0<b) (h2 : 0<c) (h3 : 0<d) (h4 : 0<e) (h5 : b≤c) (h6 : c≤d) (h7 : a≤e) (h8 : b≤e) (h9 : c≤e) (h10 : d≤e) (h11 : a≤c) : 0 ≤ G76 a b c d e := by
    rcases le_total a b with H | H
    · apply aux3 <;> linarith
    · rw [sw0]
      apply aux3 <;> linarith
  have aux5 (a b c d e : ℝ) (h0 : 0<a) (h1 : 0<b) (h2 : 0<c) (h3 : 0<d) (h4 : 0<e) (h5 : a≤b)  (h7 : c≤d) (h8 : a≤e) (h9 : b≤e) (h10 : c≤e) (h11 : d≤e) (h12 : b≤d) : 0 ≤ G76 a b c d e := by
    rcases le_total b c with H | H
    · apply aux4 <;> linarith
    · rw [sw1]
      apply aux4 <;> linarith
  have aux6 (a b c d e : ℝ) (h0 : 0<a) (h1 : 0<b) (h2 : 0<c) (h3 : 0<d) (h4 : 0<e) (h5 : a≤b) (h6 : b≤c) (h7 : d≤e) (h8 : c≤e) : 0 ≤ G76 a b c d e := by
    rcases le_total c d with H | H
    · apply aux5 <;> linarith
    · rw [sw2]
      apply aux5 <;> linarith
  have aux7 (a b c d e : ℝ) (h0 : 0<a) (h1 : 0<b) (h2 : 0<c) (h3 : 0<d) (h4 : 0<e) (h5 : b≤c) (h6 : c≤d) (h7 : d≤e) (h8 : a≤c) : 0 ≤ G76 a b c d e := by
    rcases le_total a b with H | H
    · apply aux6 <;> linarith
    · rw [sw0]
      apply aux6 <;> linarith
  have aux8 (a b c d e : ℝ) (h0 : 0<a) (h1 : 0<b) (h2 : 0<c) (h3 : 0<d) (h4 : 0<e) (h5 : a≤b)  (h7 : c≤d) (h8 : d≤e) (h9 : b≤d) : 0 ≤ G76 a b c d e := by
    rcases le_total b c with H | H
    · apply aux7 <;> linarith
    · rw [sw1]
      apply aux7 <;> linarith
  have aux9 (a b c d e : ℝ) (h0 : 0<a) (h1 : 0<b) (h2 : 0<c) (h3 : 0<d) (h4 : 0<e) (h5 : b≤c)  (h7 : a≤b) (h8 : d≤e) (h9 : c≤e) : 0 ≤ G76 a b c d e := by
    rcases le_total c d with H | H
    · apply aux8 <;> linarith
    · rw [sw2]
      apply aux8 <;> linarith
  have aux10 (a b c d e : ℝ) (h0 : 0<a) (h1 : 0<b) (h2 : 0<c) (h3 : 0<d) (h4 : 0<e) (h5 : a≤b) (h6 : b≤c) (h7 : c≤d) : 0 ≤ G76 a b c d e := by
    rcases le_total d e with H | H
    · apply aux9 <;> linarith
    · rw [sw3]
      apply aux9 <;> linarith
  have aux11 (a b c d e : ℝ) (h0 : 0<a) (h1 : 0<b) (h2 : 0<c) (h3 : 0<d) (h4 : 0<e) (h5 : b≤c) (h6 : c≤d) (h7 : a≤c) : 0 ≤ G76 a b c d e := by
    rcases le_total a b with H | H
    · apply aux10 <;> linarith
    · rw [sw0]
      apply aux10 <;> linarith
  have aux12 (a b c d e : ℝ) (h0 : 0<a) (h1 : 0<b) (h2 : 0<c) (h3 : 0<d) (h4 : 0<e) (h5 : a≤b) (h6 : c≤d) (h7 : b≤d) : 0 ≤ G76 a b c d e := by
    rcases le_total b c with H | H
    · apply aux11 <;> linarith
    · rw [sw1]
      apply aux11 <;> linarith
  have aux13 (a b c d e : ℝ) (h0 : 0<a) (h1 : 0<b) (h2 : 0<c) (h3 : 0<d) (h4 : 0<e) (h5 : a≤b) (h6 : b≤c) : 0 ≤ G76 a b c d e := by
    rcases le_total c d with H | H
    · apply aux12 <;> linarith
    · rw [sw2]
      apply aux12 <;> linarith
  have aux14 (a b c d e : ℝ) (h0 : 0<a) (h1 : 0<b) (h2 : 0<c) (h3 : 0<d) (h4 : 0<e) (h5 : b≤c) (h6 : a≤c) : 0 ≤ G76 a b c d e := by
    rcases le_total a b with H | H
    · apply aux13 <;> linarith
    · rw [sw0]
      apply aux13 <;> linarith
  have aux15 (a b c d e : ℝ) (h0 : 0<a) (h1 : 0<b) (h2 : 0<c) (h3 : 0<d) (h4 : 0<e) (h5 : a≤b) : 0 ≤ G76 a b c d e := by
    rcases le_total b c with H | H
    · apply aux14 <;> linarith
    · rw [sw1]
      apply aux14 <;> linarith
  have aux16 (a b c d e : ℝ) (h0 : 0<a) (h1 : 0<b) (h2 : 0<c) (h3 : 0<d) (h4 : 0<e) : 0 ≤ G76 a b c d e := by
    rcases le_total a b with H | H
    · apply aux15 <;> linarith
    · rw [sw0]
      apply aux15 <;> linarith
  exact aux16 a b c d e ha hb hc hd he



open Real

theorem q76 (a b c d e : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (he : 0<e) :
    ((a+b)/2)*((b+c)/2)*((c+d)/2)*((d+e)/2)*((e+a)/2) ≤
    ((a+b+c)/3)*((b+c+d)/3)*((c+d+e)/3)*((d+e+a)/3)*((e+a+b)/3) := by
  let S := a+b+c+d+e
  have hs : 0 < S := by unfold S; positivity
  have ha1 : 0 < S-a := by unfold S; linarith
  have hb1 : 0 < S-b := by unfold S; linarith
  have hc1 : 0 < S-c := by unfold S; linarith
  have hd1 : 0 < S-d := by unfold S; linarith
  have he1 : 0 < S-e := by unfold S; linarith
  have g : 3^5*((S-a)*(S-b)*(S-c)*(S-d)*(S-e)) ≤ 2^5*((S+a)*(S+b)*(S+c)*(S+d)*(S+e)) := by
    have h := g76full a b c d e ha hb hc hd he
    unfold G76 at h
    exact sub_nonneg.mp (by convert h using 1 <;> norm_num [S])
  have u := log_le_log (by positivity) g
  have g0 := q76p S (a+b) (c+d) e (by positivity) (by positivity) he (by unfold S; ring)
  have g1 := q76p S (b+c) (d+e) a (by positivity) (by positivity) ha (by unfold S; ring)
  have g2 := q76p S (c+d) (e+a) b (by positivity) (by positivity) hb (by unfold S; ring)
  have g3 := q76p S (d+e) (a+b) c (by positivity) (by positivity) hc (by unfold S; ring)
  have g4 := q76p S (e+a) (b+c) d (by positivity) (by positivity) hd (by unfold S; ring)
  simp only [show S-(a+b)=c+d+e by unfold S; ring,show S-(b+c)=d+e+a by unfold S; ring,show S-(c+d)=e+a+b by unfold S; ring,show S-(d+e)=a+b+c by unfold S; ring,show S-(e+a)=b+c+d by unfold S; ring] at g0 g1 g2 g3 g4
  have j0 := log_le_log (by positivity) g0
  have j1 := log_le_log (by positivity) g1
  have j2 := log_le_log (by positivity) g2
  have j3 := log_le_log (by positivity) g3
  have j4 := log_le_log (by positivity) g4
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [log_mul,log_div,log_pow] at j0 j1 j2 j3 j4 u ⊢
  push_cast at *
  linarith only [j0,j1,j2,j3,j4,u]

end VolOneA

#print axioms VolOneA.q76
