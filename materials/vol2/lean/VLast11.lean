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
namespace VLast11

private theorem quad (x k : ℝ) (hx : 0 ≤ x) (h1 : 1 ≤ k) (h2 : k ≤ 2) :
    x^k ≤ (2-k)*x+(k-1)*x^2 := by
  rcases hx.eq_or_lt with h|h
  · rw [←h,Real.zero_rpow (show k≠0 by linarith)]; norm_num
  have e := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr h2)
    (sub_nonneg.mpr h1) hx (sq_nonneg x) (by ring)
  rw [← Real.rpow_natCast_mul hx 2, ←Real.rpow_add h] at e
  norm_num at e
  rwa [show 2-k+2*(k-1)=k by ring] at e

private theorem midpoint (a b m k : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hm : 1≤m) (he : a+b=2*m) (h1 : 1≤k) (h2 : k≤2) :
    2/(2+m^k) ≤ 1/(2+a^k)+1/(2+b^k) := by
  have hmp : 0<m := by linarith
  have hk : 0<k := by linarith
  let M := m^k
  have hM : 1≤M := Real.one_le_rpow hm hk.le
  have hp : 0<M := by linarith
  let p := (a-b)/(2*m)
  have hu : m*(1+p)=a := by dsimp [p];field_simp;linarith only [congrArg (fun w : ℝ => m*w) he]
  have hv : m*(1-p)=b := by dsimp [p];field_simp;linarith only [congrArg (fun w : ℝ => m*w) he]
  have hl : 0 ≤ 1+p := nonneg_of_mul_nonneg_right (hu.symm ▸ ha : 0 ≤ m*(1+p)) hmp
  have hr : 0 ≤ 1-p := nonneg_of_mul_nonneg_right (hv.symm ▸ hb : 0 ≤ m*(1-p)) hmp
  let A := M*(1+k*p+(k-1)*p^2)
  let B := M*(1-k*p+(k-1)*p^2)
  have hA : a^k ≤ A := by
    rw [← hu,Real.mul_rpow hmp.le hl]
    dsimp [A,M]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [quad (1+p) k hl h1 h2]
  have hB : b^k ≤ B := by
    rw [← hv,Real.mul_rpow hmp.le hr]
    dsimp [B,M]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [quad (1-p) k hr h1 h2]
  have ha' := (Real.rpow_nonneg ha k).trans hA
  have hb' := (Real.rpow_nonneg hb k).trans hB
  apply le_trans _ (add_le_add
    (one_div_le_one_div_of_le (show 0<2+a^k by positivity) (add_le_add le_rfl hA))
    (one_div_le_one_div_of_le (show 0<2+b^k by positivity) (add_le_add le_rfl hB)))
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have hq : 0 ≤ (M-1)*k+(2-k)+M*(k-1)^2*((1+p)*(1-p)) :=
    add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hM) hk.le) (sub_nonneg.mpr h2))
      (mul_nonneg (by positivity) (mul_nonneg hl hr))
  change 2*((2+A)*(2+B)) ≤ _*(2+M)
  dsimp [A,B]
  linarith only [mul_nonneg (show 0 ≤ M*p^2 by positivity) hq]

private theorem reduced (c k : ℝ) (hc : 0≤c) (hc1 : c≤1)
    (h1 : 3/2≤k) (h2 : k≤7/4) (h3 : (3/2:ℝ)^k=2) :
    ((3-c)/2)^k*(1+c^k) ≤ 2 := by
  have hk : 1≤k := by linarith
  have hk' : k≤2 := by linarith
  rcases le_total c (1/4) with h|h
  · have hh : c^(k-1) ≤ 1/2 := by
      have hv := Real.rpow_le_rpow hc h (show 0 ≤ k-1 by linarith)
      apply hv.trans
      apply le_of_sq_le_sq _ (by norm_num)
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/4)]
      calc
        _ ≤ (1/4:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
              (by norm_num; linarith)
        _ = _ := by norm_num
    have hu : c^k ≤ c/2 := by
      have he := Real.rpow_add_of_nonneg hc (show (0:ℝ)≤1 by norm_num) (show 0≤k-1 by linarith)
      rw [Real.rpow_one,show 1+(k-1)=k by ring] at he
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left hh hc]
    have hv : ((3-c)/2)^k ≤ 2*(1-c/2+c^2/9) := by
      have hl : 0 ≤ 1-c/3 := by linarith
      rw [show (3-c)/2=(3/2)*(1-c/3) by ring,Real.mul_rpow (by norm_num) hl,h3]
      linarith only [quad _ _ hl hk hk',
        mul_nonneg hc (show 0≤k-3/2 by linarith),mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hk')]
    apply (mul_le_mul hv (add_le_add le_rfl hu) (by positivity)
      (by linarith only [hv, Real.rpow_nonneg (show 0≤(3-c)/2 by linarith) k])).trans
    linarith only [mul_nonneg (sq_nonneg c) (show 0 ≤ 5-2*c by linarith)]
  · have hq : 0 ≤ (k-1)^2*c*(1-c)+(k-1)*(2*k-1)*c+5-3*k := by
      have hpos := mul_le_mul (show 1/2 ≤ k-1 by linarith) (show 2≤2*k-1 by linarith)
        (by norm_num) (show 0≤k-1 by linarith)
      linarith only [h2,h,mul_le_mul_of_nonneg_right hpos hc,
        mul_nonneg (show 0≤(k-1)^2*c by positivity) (sub_nonneg.mpr hc1)]
    have hm : 0 ≤ (3-c)/2 := by linarith
    have h4 := quad _ _ hm hk hk'
    have h5 := quad _ _ hc hk hk'
    apply (mul_le_mul h4 (add_le_add le_rfl h5) (by positivity) ((Real.rpow_nonneg hm _).trans h4)).trans
    linarith only [mul_nonneg (sq_nonneg (c-1)) hq]

theorem ex324 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hs : a+b+c=3) :
    1 ≤ 1/(2+a^(log 2/log (3/2)))+1/(2+b^(log 2/log (3/2)))+1/(2+c^(log 2/log (3/2))) := by
  let k := log 2 / log (3/2)
  have hl := Real.log_pos (show (1:ℝ)<3/2 by norm_num)
  have h1 : 3/2 ≤ k := by
    have h := Real.log_le_log (show (0:ℝ)<(3/2)^3 by norm_num) (show (3/2:ℝ)^3≤2^2 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    dsimp [k]; rw [le_div_iff₀ hl];linarith
  have h2 : k ≤ 7/4 := by
    have h := Real.log_le_log (show (0:ℝ)<2^4 by norm_num) (show (2:ℝ)^4≤(3/2)^7 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    dsimp [k]; rw [div_le_iff₀ hl];linarith
  have h3 : (3/2:ℝ)^k=2 := by
    rw [← Real.mul_log_eq_log_iff (by norm_num) (by norm_num)]
    exact div_mul_cancel₀ _ hl.ne'
  have aux (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
      (he : x+y+z=3) (hz1 : z≤1) : 1 ≤ 1/(2+x^k)+1/(2+y^k)+1/(2+z^k) := by
    have hm : 1≤(3-z)/2 := by linarith
    have hm' : 0<(3-z)/2 := by linarith
    apply le_trans _ (add_le_add (midpoint x y ((3-z)/2) k hx hy hm (by linarith)
      (by linarith) (by linarith)) le_rfl)
    rw [div_add_div _ _ (by positivity) (by positivity),le_div_iff₀ (by positivity)]
    linarith only [reduced z k hz hz1 h1 h2 h3]
  change 1 ≤ 1/(2+a^k)+1/(2+b^k)+1/(2+c^k)
  by_cases h : c≤1
  · exact aux a b c ha hb hc hs h
  by_cases j : b≤1
  · linarith only [aux a c b ha hc hb (by linarith) j]
  · linarith only [aux b c a hb hc ha (by linarith) (by linarith)]

theorem ex324_best (k : ℝ) (hk : 0<k)
    (h : ∀ a b c : ℝ, 0≤a → 0≤b → 0≤c → a+b+c=3 →
      1 ≤ 1/(2+a^k)+1/(2+b^k)+1/(2+c^k)) : k ≤ log 2/log (3/2) := by
  have he := h (3/2) (3/2) 0 (by norm_num) (by norm_num) le_rfl (by norm_num)
  rw [Real.zero_rpow hk.ne',add_zero,← add_div] at he
  have hp : 0 < (3/2:ℝ)^k := by positivity
  have hm : (3/2:ℝ)^k ≤ 2 := by
    have h1 : 1/2 ≤ (1+1)/(2+(3/2:ℝ)^k) := by linarith only [he]
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1]
  rw [le_div_iff₀ (Real.log_pos (by norm_num)),← Real.log_rpow (by norm_num)]
  exact Real.log_le_log hp hm

end VLast11

#print axioms VLast11.ex324
#print axioms VLast11.ex324_best
