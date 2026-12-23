import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace BookJ

-- p.45 | 引理1 区间内有限个实数的算术平均仍在区间内
private theorem mean_mem (a b : ℝ) (n : ℕ) (hn : 0 < n) (x : ℕ → ℝ)
    (hx : ∀ i < n, x i ∈ Set.Icc a b) :
    (∑ i ∈ Finset.range n, x i)/(n:ℝ) ∈ Set.Icc a b := by
  have hn' : (0:ℝ) < n := by positivity
  constructor
  · rw [le_div_iff₀ hn', mul_comm]
    have h : ∑ _i ∈ Finset.range n, a ≤ ∑ i ∈ Finset.range n, x i :=
      Finset.sum_le_sum (fun i hi => (hx i (Finset.mem_range.mp hi)).1)
    simpa using h
  · rw [div_le_iff₀ hn', mul_comm]
    have h : ∑ i ∈ Finset.range n, x i ≤ ∑ _i ∈ Finset.range n, b :=
      Finset.sum_le_sum (fun i hi => (hx i (Finset.mem_range.mp hi)).2)
    simpa using h

-- p.45 | 引理1 用一个新点及 n−1 个总平均值补成第二组 n 个点
private theorem repeated_sum (n : ℕ) (hn : 0 < n) (z m : ℝ) (g : ℝ → ℝ) :
    (∑ i ∈ Finset.range n, g (if i=0 then z else m)) = (n:ℝ)*g m+(g z-g m) := by
  have he : ∀ i : ℕ, g (if i=0 then z else m) = g m+(if i=0 then g z-g m else 0) := by
    intro i
    by_cases hi : i=0
    · rw [if_pos hi, if_pos hi]
      ring
    · simp [hi]
  simp_rw [he]
  simp [Finset.sum_add_distrib, hn]

-- p.45 | 引理1 仅由闭区间上的中点凸性推出任意正整数 n 的等权 Jensen 不等式
theorem midpoint_jensen (a b : ℝ) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, 2*f ((x+y)/2) ≤ f x+f y)
    (n : ℕ) (hn : 0 < n) (x : ℕ → ℝ) (hx : ∀ i < n, x i ∈ Set.Icc a b) :
    (n:ℝ)*f ((∑ i ∈ Finset.range n, x i)/(n:ℝ)) ≤ ∑ i ∈ Finset.range n, f (x i) := by
  induction n generalizing x with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ n ih =>
    by_cases hz : n=0
    · subst n
      simp
    have hn0 : 0 < n := Nat.pos_of_ne_zero hz
    have hn' : (0:ℝ) < n := by positivity
    let m := (∑ i ∈ Finset.range (n+1), x i)/((n+1:ℕ):ℝ)
    have hm : m ∈ Set.Icc a b := mean_mem a b (n+1) hn x hx
    have hm' : (∑ i ∈ Finset.range n, x i) + x n = ((n:ℝ)+1)*m := by
      rw [← Finset.sum_range_succ]
      unfold m
      rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity)]
    let y : ℕ → ℝ := fun i => if i=0 then x n else m
    have hx' : ∀ i < n, x i ∈ Set.Icc a b :=
      fun i hi => hx i (Nat.lt_succ_of_lt hi)
    have hy : ∀ i < n, y i ∈ Set.Icc a b := by
      intro i _
      unfold y
      split
      · exact hx n (Nat.lt_succ_self n)
      · exact hm
    have sy : (∑ i ∈ Finset.range n, y i) = (n:ℝ)*m+(x n-m) :=
      repeated_sum n hn0 (x n) m id
    have sfy : (∑ i ∈ Finset.range n, f (y i)) = (n:ℝ)*f m+(f (x n)-f m) :=
      repeated_sum n hn0 (x n) m f
    have havg : ((∑ i ∈ Finset.range n, x i)/(n:ℝ) +
        (∑ i ∈ Finset.range n, y i)/(n:ℝ))/2=m := by
      rw [← add_div, div_eq_iff (by norm_num : (2:ℝ)≠0), div_eq_iff hn'.ne']
      linarith only [hm',sy]
    have hmid := hf _ (mean_mem a b n hn0 x hx') _ (mean_mem a b n hn0 y hy)
    rw [havg] at hmid
    have h₁ := ih hn0 x hx'
    have h₂ := ih hn0 y hy
    rw [sfy] at h₂
    change ((n+1:ℕ):ℝ)*f m ≤ ∑ i ∈ Finset.range (n+1), f (x i)
    rw [Nat.cast_add, Nat.cast_one, Finset.sum_range_succ]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hmid hn'.le]

end BookJ

-- 对每项公开声明检查全部传递公理依赖。


namespace BookJ
open Real Finset
theorem geom_mean (a b : ℝ) (ha : 0≤a) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, 2*f (√(x*y)) ≤ f x+f y)
    (n : ℕ) (hn : 0<n) (x : ℕ → ℝ) (hx : ∀ i<n, x i ∈ Set.Icc a b) :
    (n:ℝ)*f ((∏ i ∈ range n,x i)^((n:ℝ)⁻¹)) ≤ ∑ i ∈ range n, f (x i) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  by_cases h : ∃ i<n, x i=0
  · obtain ⟨i,hi,hi0⟩ := h
    have h0 := hx i hi
    rw [hi0] at h0
    rw [prod_eq_zero (mem_range.mpr hi) hi0,zero_rpow (inv_pos.mpr hp).ne']
    have v : ∀ j ∈ range n, f 0 ≤ f (x j) := by
      intro j hj
      have p := hf _ h0 _ (hx j (mem_range.mp hj))
      rw [zero_mul, Real.sqrt_zero] at p
      linarith
    simpa using sum_le_sum v
  push_neg at h
  have pos (i : ℕ) (hi : i < n) : 0 < x i := lt_of_le_of_ne (ha.trans (hx i hi).1) (h i hi).symm
  obtain ⟨i,hi,hh⟩ := exists_min_image (range n) x (nonempty_range_iff.mpr hn.ne')
  have hb := (pos i (mem_range.mp hi)).trans_le (hx i (mem_range.mp hi)).2
  let I := Set.Icc (log (x i)) (log b)
  have m (t : ℝ) (ht : t ∈ I) : exp t ∈ Set.Icc a b :=
    ⟨(hx i (mem_range.mp hi)).1.trans ((log_le_iff_le_exp (pos i (mem_range.mp hi))).mp ht.1),
      (le_log_iff_exp_le hb).mp ht.2⟩
  have mid : ∀ u ∈ I, ∀ v ∈ I, 2*f (exp ((u+v)/2)) ≤ f (exp u)+f (exp v) := by
    intro u hu v hv
    have g := hf _ (m _ hu) _ (m _ hv)
    rw [← exp_add,Real.sqrt_eq_rpow,← Real.exp_mul, one_div, ← div_eq_mul_inv] at g
    exact g
  have hxlog (j : ℕ) (hj : j<n) : log (x j) ∈ I :=
    ⟨log_le_log (pos i (mem_range.mp hi)) (hh _ (mem_range.mpr hj)),log_le_log (pos j hj) (hx j hj).2⟩
  have p := midpoint_jensen _ _ (fun u => f (exp u)) mid n hn (fun j => log (x j)) hxlog
  rw [Real.rpow_def_of_pos (prod_pos (fun j hj => pos j (mem_range.mp hj))),
    Real.log_prod (range n) x (fun j hj => (pos j (mem_range.mp hj)).ne'),← div_eq_mul_inv]
  apply p.trans
  exact sum_le_sum fun j hj => by dsimp only; rw [exp_log (pos j (mem_range.mp hj))]

theorem weighted_from_two {a b : ℝ} (f : ℝ → ℝ)
    (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ∀ u v : ℝ, 0≤u → 0≤v → u+v=1 →
      f (u*x+v*y) ≤ u*f x+v*f y)
    {n : ℕ} (x w : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Icc a b)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    f (∑ i, w i*x i) ≤ ∑ i, w i*f (x i) := by
  have hf : ConvexOn ℝ (Set.Icc a b) f := ⟨convex_Icc a b,
    fun x hx y hy u v hu hv he => h x hx y hy u v hu hv he⟩
  simpa only [smul_eq_mul] using hf.map_sum_le (t := univ) (w := w) (p := x)
    (fun i _ => hw i) hs (fun i _ => hx i)

theorem harmonic (a b : ℝ) (ha : 0<a) (hab : a≤b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, 2*f (2/(1/x+1/y)) ≤ f x+f y)
    (n : ℕ) (hn : 0<n) (x : ℕ → ℝ) (hx : ∀ i<n, x i ∈ Set.Icc a b) :
    (n:ℝ)*f (n/(∑ i ∈ range n,1/x i)) ≤ ∑ i ∈ range n, f (x i) := by
  have hb := ha.trans_le hab
  have m (u : ℝ) (hu : u ∈ Set.Icc b⁻¹ a⁻¹) : u⁻¹ ∈ Set.Icc a b := by
    have hp := (inv_pos.mpr hb).trans_le hu.1
    constructor
    · simpa using one_div_le_one_div_of_le hp hu.2
    · simpa using one_div_le_one_div_of_le (inv_pos.mpr hb) hu.1
  have mid : ∀ u ∈ Set.Icc b⁻¹ a⁻¹, ∀ v ∈ Set.Icc b⁻¹ a⁻¹,
      2*f (((u+v)/2)⁻¹) ≤ f u⁻¹+f v⁻¹ := by
    intro u hu v hv
    simpa only [one_div,inv_inv,inv_div] using hf _ (m u hu) _ (m v hv)
  have xi (j : ℕ) (hj : j<n) : (x j)⁻¹ ∈ Set.Icc b⁻¹ a⁻¹ :=
    ⟨by simpa only [one_div] using one_div_le_one_div_of_le (ha.trans_le (hx j hj).1) (hx j hj).2,
      by simpa only [one_div] using one_div_le_one_div_of_le ha (hx j hj).1⟩
  simpa only [inv_inv,inv_div,one_div] using
    midpoint_jensen _ _ (fun u => f u⁻¹) mid n hn (fun i => (x i)⁻¹) xi
end BookJ

#print axioms BookJ.midpoint_jensen
#print axioms BookJ.geom_mean
#print axioms BookJ.weighted_from_two
#print axioms BookJ.harmonic
