import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace BookA

private lemma logRatio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ x / y - 1 := by
  rw [← Real.log_div hx.ne' hy.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hx hy)

private lemma logRatioStrict {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    Real.log x - Real.log y < x / y - 1 := by
  rw [← Real.log_div hx.ne' hy.ne']
  exact Real.log_lt_sub_one_of_pos (div_pos hx hy) (fun h => hne ((div_eq_one_iff_eq hy.ne').mp h))

private lemma threeSum {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : 1 ≤ x * y * z) : 3 ≤ x + y + z := by
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1) h
  rw [Real.log_one, Real.log_mul (mul_pos hx hy).ne' hz.ne', Real.log_mul hx.ne' hy.ne'] at hlog
  linarith only [hlog, Real.log_le_sub_one_of_pos hx, Real.log_le_sub_one_of_pos hy,
    Real.log_le_sub_one_of_pos hz]

private lemma threeMean {x y z m : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hm : 0 < m) (h : m ^ 3 ≤ x * y * z) : 3 * m ≤ x + y + z := by
  have h' : 1 ≤ x / m * (y / m) * (z / m) := by
    rw [div_mul_div_comm, div_mul_div_comm, le_div_iff₀ (by positivity)]
    linarith
  have g := threeSum (div_pos hx hm) (div_pos hy hm) (div_pos hz hm) h'
  rw [← add_div, ← add_div, le_div_iff₀ hm] at g
  exact g

private lemma twoRecip {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    4 / (x + y) ≤ 1 / x + 1 / y := by
  have hxy := add_pos hx hy
  field_simp
  rw [div_le_div_iff₀ hxy (mul_pos hx hy)]
  nlinarith [sq_nonneg (x - y)]

-- p.4 | 案例1（1）三元式，在分母为正的完整定义域成立
theorem nesbitt3 (a b c : ℝ) (hab : 0 < a + b) (hbc : 0 < b + c) (hca : 0 < c + a) :
    3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  have h₁ := logRatio hab hbc
  have h₂ := logRatio hbc hca
  have h₃ := logRatio hca hab
  have h₄ := logRatio hca hbc
  have h₅ := logRatio hab hca
  have h₆ := logRatio hbc hab
  have e₁ := div_self hab.ne'
  have e₂ := div_self hbc.ne'
  have e₃ := div_self hca.ne'
  simp only [add_div] at h₁ h₂ h₃ h₄ h₅ h₆ e₁ e₂ e₃
  linarith

private lemma pairedSum {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hab : 0 < a + b) (hbc : 0 < b + c) (hcd : 0 < c + d)
    (hda : 0 < d + a) :
    4 ≤ (a + c) / (b + c) + (b + d) / (c + d) + (a + c) / (d + a) + (b + d) / (a + b) := by
  have h := mul_le_mul_of_nonneg_left (twoRecip hbc hda) (add_nonneg ha hc)
  have g := mul_le_mul_of_nonneg_left (twoRecip hcd hab) (add_nonneg hb hd)
  rw [show c + d + (a + b) = b + c + (d + a) by ring] at g
  have hsum : 0 < b + c + (d + a) := add_pos hbc hda
  calc
    (4 : ℝ) = (a+c) * (4/(b+c+(d+a))) + (b+d) * (4/(b+c+(d+a))) := by
      field_simp
      ring
    _ ≤ _ := by
      simp only [mul_add, ← mul_div_assoc, mul_one] at h g ⊢
      linarith only [h, g]

private lemma nesbitt4aux {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hab : 0 < a + b) (hbc : 0 < b + c) (hcd : 0 < c + d)
    (hda : 0 < d + a) :
    (a + b) / (b + c) + (b + c) / (c + d) + (c + d) / (d + a) + (d + a) / (a + b)
      ≤ 2 * (a / (b + c) + b / (c + d) + c / (d + a) + d / (a + b)) := by
  have hp := pairedSum ha hb hc hd hab hbc hcd hda
  have e₁ := div_self hab.ne'
  have e₂ := div_self hbc.ne'
  have e₃ := div_self hcd.ne'
  have e₄ := div_self hda.ne'
  simp only [add_div] at hp e₁ e₂ e₃ e₄ ⊢
  linarith only [hp, e₁, e₂, e₃, e₄]

-- p.4 | 案例1（2）四元式，允许不相邻的两项为零
theorem nesbitt4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hab : 0 < a + b) (hbc : 0 < b + c) (hcd : 0 < c + d)
    (hda : 0 < d + a) :
    2 ≤ a / (b + c) + b / (c + d) + c / (d + a) + d / (a + b) := by
  linarith only [nesbitt4aux ha hb hc hd hab hbc hcd hda, logRatio hab hbc,
    logRatio hbc hcd, logRatio hcd hda, logRatio hda hab]

-- p.5 | 案例1（2）修订后全部等号情形的充要条件
theorem nesbitt4_eq {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hab : 0 < a + b) (hbc : 0 < b + c) (hcd : 0 < c + d)
    (hda : 0 < d + a) :
    a / (b + c) + b / (c + d) + c / (d + a) + d / (a + b) = 2 ↔ a = c ∧ b = d := by
  constructor
  · intro hs
    have g := nesbitt4aux ha hb hc hd hab hbc hcd hda
    constructor
    · by_contra h
      have hne : a + b ≠ b + c := by intro e; apply h; linarith
      linarith only [hs, g, logRatioStrict hab hbc hne, logRatio hbc hcd,
        logRatio hcd hda, logRatio hda hab]
    · by_contra h
      have hne : b + c ≠ c + d := by intro e; apply h; linarith
      linarith only [hs, g, logRatio hab hbc, logRatioStrict hbc hcd hne,
        logRatio hcd hda, logRatio hda hab]
  · rintro ⟨rfl, rfl⟩
    rw [add_comm b a]
    field_simp
    ring

-- p.5 | 案例1（2）原取等列表遗漏的正数例子
theorem nesbitt4_witness :
    (1 : ℝ) / (2 + 1) + 2 / (1 + 2) + 1 / (2 + 1) + 2 / (1 + 2) = 2 ∧ (1 : ℝ) ≠ 2 := by
  norm_num

-- p.5 | 例1.1.1 全式
theorem ex01 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : a + b + c = 3) :
    a * b + b * c + c * a ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  have step (x : ℝ) (hx : 0 < x) : 3 * x ≤ x^2 + 2 * Real.sqrt x := by
    have e := Real.sq_sqrt hx.le
    have h := threeMean (pow_pos hx 2) (Real.sqrt_pos.2 hx) (Real.sqrt_pos.2 hx) hx
      (by rw [mul_assoc, ← pow_two, e]; exact le_of_eq (by ring))
    linarith only [h]
  have hsq : (a+b+c)^2 = 9 := by rw [hs]; norm_num
  linarith only [hsq, hs, step a ha, step b hb, step c hc]

-- p.5–6 | 例1.1.2 全式，包含配系数后的三项估计
theorem ex02 {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hp : x*y*z = 1) :
    3/4 ≤ x^3/((1+y)*(1+z)) + y^3/((1+z)*(1+x)) + z^3/((1+x)*(1+y)) := by
  have step (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
      3*(a/4) ≤ a^3/((1+b)*(1+c)) + (1+b)/8 + (1+c)/8 := by
    apply threeMean <;> try positivity
    exact le_of_eq (by field_simp; ring)
  linarith only [step x y z hx hy hz, step y z x hy hz hx, step z x y hz hx hy,
    threeSum hx hy hz hp.ge]

private lemma ex03half {x y z g : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hg : 0 < g) (hp : g^3 = x*y*z) :
    (x + y + z) / g ≤ x/y + y/z + z/x := by
  have step (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
      (h : g^3 = a*b*c) : 3 * (a/g) ≤ a/b + a/b + b/c := by
    apply threeMean <;> try positivity
    rw [div_pow, h]
    exact le_of_eq (by field_simp; ring)
  rw [add_div, add_div]
  linarith only [step x y z hx hy hz hp, step y z x hy hz hx (by rw [hp]; ring),
    step z x y hz hx hy (by rw [hp]; ring)]

-- p.6 | 例1.1.3 展开的正反两个循环和在 (1,2,4) 不等
theorem ex03_two_cycles :
    (1 : ℝ)/2 + 2/4 + 4/1 ≠ 1/4 + 4/2 + 2/1 := by norm_num

-- p.6 | 例1.1.3 全式，g 为 xyz 的正立方根，补逆向循环
theorem ex03 {x y z g : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hg : 0 < g) (hp : g^3 = x*y*z) :
    2 + 2*(x+y+z)/g ≤ (1+x/y)*(1+y/z)*(1+z/x) := by
  have hf := ex03half hx hy hz hg hp
  have hr := ex03half hx hz hy hg (by rw [hp]; ring)
  rw [show x+z+y=x+y+z by ring] at hr
  have expand : (1+x/y)*(1+y/z)*(1+z/x) =
      2 + (x/y + y/z + z/x) + (x/z + z/y + y/x) := by field_simp; ring
  rw [expand, mul_div_assoc]
  linarith only [hf, hr]

-- p.6 | 例1.1.4 全式，对非负实数亦成立
theorem ex04 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    16 * (a*b*c+b*c*d+c*d*a+d*a*b) ≤ (a+b+c+d)^3 := by
  linarith only [mul_nonneg (sq_nonneg (a-b)) (add_nonneg hc hd),
    mul_nonneg (sq_nonneg (c-d)) (add_nonneg ha hb),
    mul_nonneg (sq_nonneg (a+b-(c+d))) (show 0 ≤ a+b+c+d by positivity)]

private lemma amCube {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * (x*y*z) ≤ (x+y+z)^3 := by
  linarith only [mul_nonneg (sq_nonneg (x+y-2*z)) (show 0 ≤ 4*x+4*y+z by positivity),
    mul_nonneg (sq_nonneg (x-y)) hz]

-- p.7 | 例1.1.5 修正后的三元 AM–GM 立方形式及换元后完整估计
theorem ex05_substitution {m n p : ℝ} (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) :
    27 * (m*n*p) ≤ (m+n+p)^3 ∧
    36 * Real.sqrt (m*n*p) ≤ (m+n+p)*(m^2+n^2+p^2+9) := by
  have h := amCube hm.le hn.le hp.le
  refine ⟨h, ?_⟩
  let u := m + n + p
  have hu : 0 < u := by unfold u; positivity
  have h1 : u^2 ≤ 3*(m^2+n^2+p^2) := by
    unfold u
    linarith only [sq_nonneg (m-n), sq_nonneg (n-p), sq_nonneg (p-m)]
  have h2 : 432*u ≤ (u^2+27)^2 := by
    linarith only [mul_nonneg (sq_nonneg (u-3)) (show 0 ≤ u^2+6*u+81 by positivity)]
  have h3 : (36 * Real.sqrt (m*n*p))^2 ≤ (u*((u^2+27)/3))^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    change 27*(m*n*p) ≤ u^3 at h
    rw [mul_pow u, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [h, mul_le_mul_of_nonneg_left h2 (sq_nonneg u)]
  have h4 : 36 * Real.sqrt (m*n*p) ≤ u*((u^2+27)/3) :=
    le_of_sq_le_sq h3 (by positivity)
  have h5 : (u^2+27)/3 ≤ m^2+n^2+p^2+9 := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<3)]
    linarith only [h1]
  exact h4.trans (mul_le_mul_of_nonneg_left h5 hu.le)

-- p.6–7 | 例1.1.5 周长为三的三角形全式
theorem ex05 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a+b+c=3) (ha' : a < b+c) (hb' : b < c+a) (hc' : c < a+b) :
    9/(a*b+b*c+c*a) ≤
    1/Real.sqrt (a+b-c) + 1/Real.sqrt (b+c-a) + 1/Real.sqrt (c+a-b) := by
  let x := Real.sqrt (b+c-a)
  let y := Real.sqrt (c+a-b)
  let z := Real.sqrt (a+b-c)
  have hx : 0 < x := Real.sqrt_pos.2 (sub_pos.mpr ha')
  have hy : 0 < y := Real.sqrt_pos.2 (sub_pos.mpr hb')
  have hz : 0 < z := Real.sqrt_pos.2 (sub_pos.mpr hc')
  have hx2 : x^2=b+c-a := Real.sq_sqrt (sub_nonneg.mpr ha'.le)
  have hy2 : y^2=c+a-b := Real.sq_sqrt (sub_nonneg.mpr hb'.le)
  have hz2 : z^2=a+b-c := Real.sq_sqrt (sub_nonneg.mpr hc'.le)
  have h := (ex05_substitution (mul_pos hx hy) (mul_pos hy hz) (mul_pos hz hx)).2
  have hd : (x*y)^2+(y*z)^2+(z*x)^2+9 = 4*(a*b+b*c+c*a) := by
    rw [mul_pow, mul_pow, mul_pow, hx2, hy2, hz2]
    linarith only [show (a+b+c)^2=9 by rw [hs]; norm_num]
  rw [hd, show x*y*(y*z)*(z*x)=(x*y*z)^2 by ring, Real.sqrt_sq (by positivity)] at h
  change _ ≤ 1/z+1/x+1/y
  have e : 1/z+1/x+1/y = (x*y+y*z+z*x)/(x*y*z) := by field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

private lemma cubeFraction {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a*b*c / (a^3+b^3+a*b*c) ≤ c/(a+b+c) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sq_nonneg (a-b)) (show 0 ≤ c*(a+b) by positivity)]

-- p.8 | 例1.1.7 全式
theorem ex07 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    1/(a^3+b^3+a*b*c) + 1/(b^3+c^3+a*b*c) + 1/(c^3+a^3+a*b*c) ≤ 1/(a*b*c) := by
  have h₁ := cubeFraction ha hb hc
  have h₂ := cubeFraction hb hc ha
  have h₃ := cubeFraction hc ha hb
  rw [show b*c*a=a*b*c by ring, show b+c+a=a+b+c by ring] at h₂
  rw [show c*a*b=a*b*c by ring, show c+a+b=a+b+c by ring] at h₃
  apply le_of_mul_le_mul_left _ (show 0 < a*b*c by positivity)
  simp only [mul_add, ← mul_div_assoc, mul_one]
  rw [div_self (by positivity : a*b*c ≠ 0)]
  have h := div_self (by positivity : a+b+c ≠ 0)
  simp only [add_div] at h
  linarith only [h₁, h₂, h₃, h]

private lemma logTangent {x u : ℝ} (h : 0 < x) (hu : 0 < u) :
    u * Real.log x - u * Real.log u ≤ x-u := by
  rw [← mul_sub]
  apply (mul_le_mul_of_nonneg_left (logRatio h hu) hu.le).trans
  exact le_of_eq (by field_simp)

private lemma ex09aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    20*x^5 ≤ 10*(x^4/y^3)+6*(x^5*y^5)+3*x^10+1 := by
  have h₁ := logTangent (div_pos (pow_pos hx 4) (pow_pos hy 3)) (pow_pos hx 5)
  have h₂ := logTangent (mul_pos (pow_pos hx 5) (pow_pos hy 5)) (pow_pos hx 5)
  have h₃ := logTangent (pow_pos hx 10) (pow_pos hx 5)
  have h₄ := logTangent (show (0:ℝ)<1 by norm_num) (pow_pos hx 5)
  rw [Real.log_div (by positivity) (by positivity)] at h₁
  rw [Real.log_mul (by positivity) (by positivity)] at h₂
  simp only [Real.log_pow, Real.log_one] at h₁ h₂ h₃ h₄
  norm_num at h₁ h₂ h₃ h₄
  linarith only [h₁, h₂, h₃, h₄]

-- p.8–9 | 例1.1.9 全式，把两轮均值估计合并为二十项
theorem ex09 {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hs : x^5+y^5+z^5=3) : 3 ≤ x^4/y^3+y^4/z^3+z^4/x^3 := by
  have hsq : (x^5+y^5+z^5)^2=9 := by rw [hs]; norm_num
  linarith only [ex09aux hx hy, ex09aux hy hz, ex09aux hz hx, hs, hsq]

-- p.9 | 例1.1.10 两个五项估计相加时第二项应为一次和
theorem ex10_add (L P Q : ℝ) (h₁ : 5*P ≤ 2*L+Q) (h₂ : 5*Q ≤ 2*L+P) :
    5*P + 5*Q ≤ 4*L + Q + P ∧ P + Q ≤ L := by
  constructor <;> linarith

-- p.9 | 例1.1.10 完整根式不等式
theorem ex10 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : a*b*c = 1) :
    3 ≤ Real.sqrt ((a+b)/(a+1)) + Real.sqrt ((b+c)/(b+1)) + Real.sqrt ((c+a)/(c+1)) := by
  have h₁ := threeSum ha hb hc hp.ge
  have h₂ : 3 ≤ a*b + b*c + c*a := by
    apply threeSum <;> try positivity
    rw [show a*b*(b*c)*(c*a)=(a*b*c)^2 by ring, hp]
    norm_num
  have hprod : (a+1)*(b+1)*(c+1) ≤ (a+b)*(b+c)*(c+a) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂), h₁, h₂, hp]
  apply threeSum <;> try positivity
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    div_mul_div_comm, div_mul_div_comm]
  have hr : 1 ≤ (a+b)*(b+c)*(c+a) / ((a+1)*(b+1)*(c+1)) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact hprod
  exact (Real.sqrt_one.ge).trans (Real.sqrt_le_sqrt hr)

-- p.9–10 | 例1.1.11 实指数三角形不等式全式
theorem ex11 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha' : a < b+c) (hb' : b < c+a) (hc' : c < a+b) :
    (a+b-c)^a * (b+c-a)^b * (c+a-b)^c ≤ a^a*b^b*c^c := by
  have hx := sub_pos.mpr hc'
  have hy := sub_pos.mpr ha'
  have hz := sub_pos.mpr hb'
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hx, Real.log_rpow hy, Real.log_rpow hz, Real.log_rpow ha,
    Real.log_rpow hb, Real.log_rpow hc]
  linarith only [logTangent hx ha, logTangent hy hb, logTangent hz hc]

-- p.10 | 例1.1.12 式（1）原印末项在 (0,1,1) 下使最后一步失效
theorem ex12_counterexample :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c=2 ∧
    a*b*(a^2+b^2)+b*c*(b^2+c^2)+c*a*(c^2+a^2) < 2*(a^2*b^2+b^2*c^2+c^2*b^2) := by
  exact ⟨0, 1, 1, by norm_num⟩

-- p.10 | 例1.1.12 修正式（1）最后一步与完整结论
theorem ex12 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=2) :
    2*(a^2*b^2+b^2*c^2+c^2*a^2) ≤ a*b*(a^2+b^2)+b*c*(b^2+c^2)+c*a*(c^2+a^2) ∧
    a^2*b^2+b^2*c^2+c^2*a^2 ≤ 1 := by
  have h1 : 2*(a^2*b^2+b^2*c^2+c^2*a^2) ≤ a*b*(a^2+b^2)+b*c*(b^2+c^2)+c*a*(c^2+a^2) := by
    linarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (a-b)),
      mul_nonneg (mul_nonneg hb hc) (sq_nonneg (b-c)),
      mul_nonneg (mul_nonneg hc ha) (sq_nonneg (c-a))]
  have h2 : (a+b+c)^4 = 16 := by rw [hs]; norm_num
  refine ⟨h1, ?_⟩
  linarith only [h1, h2, sq_nonneg (a^2+b^2+c^2-2*(a*b+b*c+c*a)),
    show 0 ≤ a*b*c*(a+b+c) by positivity]

private lemma ex13aux {a b d : ℝ} (c : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    (a+c)/(a+b) + (Real.log b + Real.log (d+a) - (Real.log a + Real.log (a+b))) ≤
      (a*c+b*d)/(a^2+a*b) := by
  have h := logRatio (mul_pos hb (add_pos hd ha)) (mul_pos ha (add_pos ha hb))
  rw [Real.log_mul hb.ne' (add_pos hd ha).ne', Real.log_mul ha.ne' (add_pos ha hb).ne'] at h
  have heq : (a*c+b*d)/(a^2+a*b) = (a+c)/(a+b) + (b*(d+a)/(a*(a+b))-1) := by
    rw [show a^2+a*b = a*(a+b) by ring]
    field_simp
    ring
  rw [heq]
  exact add_le_add_left h _

-- p.10–11 | 例1.1.13 四元循环分式全式
theorem ex13 {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    4/(a*c+b*d) ≤ 1/(a^2+a*b)+1/(b^2+b*c)+1/(c^2+c*d)+1/(d^2+d*a) := by
  have hp := pairedSum ha.le hd.le hc.le hb.le (add_pos ha hd) (add_pos hd hc)
    (add_pos hc hb) (add_pos hb ha)
  rw [add_comm d c, add_comm c b, add_comm b a, add_comm a d, add_comm d b] at hp
  have h₁ := ex13aux c ha hb hd
  have h₂ := ex13aux d hb hc ha
  have h₃ := ex13aux a hc hd hb
  have h₄ := ex13aux b hd ha hc
  rw [show b*d+c*a=a*c+b*d by ring] at h₂
  rw [show c*a+d*b=a*c+b*d by ring, add_comm c a] at h₃
  rw [show d*b+a*c=a*c+b*d by ring, add_comm d b] at h₄
  rw [div_le_iff₀ (by positivity), mul_comm]
  simp only [mul_add, ← mul_div_assoc, mul_one]
  linarith only [hp, h₁, h₂, h₃, h₄]

private lemma ex14aux {a b c d e : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (h : e ≤ a+d) (hs : a+b+c+d+e=5) :
    a*b*c+b*c*d+c*d*e+d*e*a+e*a*b ≤ 5 := by
  have h₁ : (a+c+b+d)^2 = (5-e)^2 := by rw [show a+c+b+d=5-e by linarith]
  have h₂ : (b+c+(a+d-e))^3 = (5-2*e)^3 := by rw [show b+c+(a+d-e)=5-2*e by linarith]
  have h₃ := amCube hb hc (sub_nonneg.mpr h)
  rw [h₂] at h₃
  linarith only [h₃, congrArg (fun t : ℝ => e*t) h₁,
    mul_nonneg he (sq_nonneg (a+c-(b+d))),
    mul_nonneg (sq_nonneg (e-1)) (show 0 ≤ e+8 by positivity)]

-- p.11 | 例1.1.14 全式，用一次循环移位确保三项 AM–GM 的适用条件
theorem ex14 {a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hs : a+b+c+d+e=5) :
    a*b*c+b*c*d+c*d*e+d*e*a+e*a*b ≤ 5 := by
  by_cases h : e ≤ a+d
  · exact ex14aux hb hc he h hs
  · have hh := ex14aux (a := b) (d := e) hc hd ha (by linarith) (by linarith)
    linarith only [hh]

private lemma threeRecip {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    9 / (x+y+z) ≤ 1/x + 1/y + 1/z := by
  rw [div_le_iff₀ (by positivity)]
  simp only [add_mul, mul_add, div_mul_eq_mul_div, one_mul, div_self hx.ne', div_self hy.ne',
    div_self hz.ne']
  linarith only [logRatio hx hy, logRatio hy hz, logRatio hz hx, logRatio hy hx,
    logRatio hz hy, logRatio hx hz]

-- p.11 | 例1.1.15 注（2）加强式，正数域严格成立
theorem ex15_strong {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    1/a^2 + 4/(a^2+b^2) + 12/(a^2+b^2+c^2) + 18/(a^2+b^2+c^2+d^2) <
    (1/a+1/b+1/c+1/d)^2 := by
  have h₁ : 4/(a^2+b^2) ≤ 2/(a*b) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [sq_nonneg (a-b)]
  have h₂ : 4/(a^2+b^2+c^2) ≤ 1/(a*c)+1/(b*c) := by
    apply le_trans _ (twoRecip (mul_pos ha hc) (mul_pos hb hc))
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith only [sq_nonneg (a-c), sq_nonneg (b-c), sq_nonneg a, sq_nonneg b]
  have h₃ : 4/(a^2+b^2+c^2) ≤ 1/b^2 + 1/c^2 := by
    apply le_trans _ (twoRecip (pow_pos hb 2) (pow_pos hc 2))
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith only [sq_nonneg a]
  have h₄ : 9/(a^2+b^2+c^2+d^2) ≤ 1/(a*d)+1/(b*d)+1/(c*d) := by
    apply le_trans _ (threeRecip (mul_pos ha hd) (mul_pos hb hd) (mul_pos hc hd))
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith only [sq_nonneg (2*a-d), sq_nonneg (2*b-d), sq_nonneg (2*c-d), sq_nonneg d]
  simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁, h₂, h₃, h₄, sq_pos_of_pos (inv_pos.mpr hd)]

-- p.11 | 例1.1.15 原题全式
theorem ex15 {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    1/a^2 + 4/(a^2+b^2) + 9/(a^2+b^2+c^2) + 16/(a^2+b^2+c^2+d^2) ≤
    (1/a+1/b+1/c+1/d)^2 := by
  apply le_trans _ (ex15_strong ha hb hc hd).le
  exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    (div_le_div_of_nonneg_right (by norm_num) (by positivity))

private lemma cubicDiscriminant {x y z : ℝ} (hs : x+y+z=0) :
    54*(x*y*z)^2 ≤ (x^2+y^2+z^2)^3 := by
  have h : (x^2+y^2+z^2)^3 - 54*(x*y*z)^2 = 2*((x-y)*(y-z)*(z-x))^2 := by
    rw [show z= -x-y by linarith]; ring
  linarith only [h, sq_nonneg ((x-y)*(y-z)*(z-x))]

private lemma quarticEstimate (s u v : ℝ) (hu : 0 ≤ u) (hv : 54*v^2 ≤ u^3) :
    512*(s*v)^2 ≤ (s^2+u)^4 := by
  have h : 0 ≤ (u-3*s^2)^2*(27*u^2+14*u*s^2+3*s^4) := by positivity
  linarith only [h, mul_le_mul_of_nonneg_left hv (sq_nonneg s)]

-- p.12 | 例1.1.16 对所有实数的完整上界，含零与异号情形
theorem ex16_upper (a b c : ℝ) :
    |a*b*(a^2-b^2)+b*c*(b^2-c^2)+c*a*(c^2-a^2)| ≤
    (9 * Real.sqrt 2 / 32) * (a^2+b^2+c^2)^2 := by
  have hc := cubicDiscriminant (x := a-b) (y := b-c) (z := c-a) (by ring)
  have hg := quarticEstimate (a+b+c) _ _ (by positivity) hc
  rw [show (a+b+c)^2 + ((a-b)^2 + (b-c)^2 + (c-a)^2) = 3*(a^2+b^2+c^2) by ring,
    show (a+b+c)*((a-b)*(b-c)*(c-a)) =
      -(a*b*(a^2-b^2)+b*c*(b^2-c^2)+c*a*(c^2-a^2)) by ring, neg_sq] at hg
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  linarith only [hg]

-- p.12 | 例1.1.16 由非零等号例证明每个可行常数的下界
theorem ex16_sharp {M : ℝ} (h : ∀ a b c : ℝ,
    |a*b*(a^2-b^2)+b*c*(b^2-c^2)+c*a*(c^2-a^2)| ≤ M * (a^2+b^2+c^2)^2) :
    9 * Real.sqrt 2 / 32 ≤ M := by
  let r := Real.sqrt 2
  have hr : r^2=2 := Real.sq_sqrt (by norm_num)
  have g := h (2-3*r) 2 (2+3*r)
  have g' := (neg_le_abs _).trans g
  have h1 : (2-3*r)^2 + 2^2 + (2+3*r)^2 = 48 := by linarith only [hr]
  have h2 : -((2-3*r)*2*((2-3*r)^2-2^2) + 2*(2+3*r)*(2^2-(2+3*r)^2) +
      (2+3*r)*(2-3*r)*((2+3*r)^2-(2-3*r)^2)) = 324*r^3 := by ring
  rw [h1, h2, pow_succ r 2, hr] at g'
  change 9*r/32 ≤ M
  linarith only [g']

-- p.6 | 例1.1.3 原题，以实数幂表示正立方根
theorem ex03_rpow {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    2 + 2*(x+y+z)/(x*y*z)^(1/3:ℝ) ≤ (1+x/y)*(1+y/z)*(1+z/x) := by
  have hp := mul_pos (mul_pos hx hy) hz
  apply ex03 hx hy hz (Real.rpow_pos_of_pos hp _)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  norm_num

private lemma fifthFraction {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : x*y*z=1) : x*y/(x^5+x*y+y^5) ≤ z/(x+y+z) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    x*y*(x+y+z) = z*(x^2*y^2*(x+y)+x*y) := by linear_combination -x*y*(x+y)*hp
    _ ≤ z*(x^5+x*y+y^5) := by
      apply mul_le_mul_of_nonneg_left _ hz.le
      linarith only [mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ (x+y)*(x^2+x*y+y^2) by positivity)]

-- p.8 | 例1.1.7 附题，积为一的五次分式全式
theorem ex07_note {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hp : x*y*z=1) :
    x*y/(x^5+x*y+y^5) + y*z/(y^5+y*z+z^5) + z*x/(z^5+z*x+x^5) ≤ 1 := by
  have h₁ := fifthFraction hx hy hz hp
  have h₂ := fifthFraction hy hz hx (by linarith only [hp])
  have h₃ := fifthFraction hz hx hy (by linarith only [hp])
  rw [show y+z+x=x+y+z by ring] at h₂
  rw [show z+x+y=x+y+z by ring] at h₃
  have h := div_self (by positivity : x+y+z ≠ 0)
  simp only [add_div] at h
  linarith only [h₁, h₂, h₃, h]

-- p.12 | 例1.1.16 所有可行常数的最小值
theorem ex16 : IsLeast {M : ℝ | ∀ a b c : ℝ,
    |a*b*(a^2-b^2)+b*c*(b^2-c^2)+c*a*(c^2-a^2)| ≤ M*(a^2+b^2+c^2)^2}
    (9 * Real.sqrt 2 / 32) :=
  ⟨ex16_upper, fun _ h => ex16_sharp h⟩

-- p.12 | 结语未配系数的局部估计成立，但在原题取等点处严格
theorem ex02_unscaled {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    3*x ≤ x^3/((1+y)*(1+z)) + (y+1) + (z+1) ∧
    (3:ℝ)*1 < 1^3/((1+1)*(1+1)) + (1+1) + (1+1) := by
  refine ⟨?_, by norm_num⟩
  apply threeMean <;> try positivity
  rw [add_comm y 1, add_comm z 1, mul_assoc]
  exact (div_mul_cancel₀ _ (by positivity)).ge

end BookA

-- 对每项公开声明检查全部传递公理依赖。

#print axioms BookA.nesbitt3
#print axioms BookA.nesbitt4
#print axioms BookA.nesbitt4_eq
#print axioms BookA.nesbitt4_witness
#print axioms BookA.ex01
#print axioms BookA.ex02
#print axioms BookA.ex03_two_cycles
#print axioms BookA.ex03
#print axioms BookA.ex04
#print axioms BookA.ex05_substitution
#print axioms BookA.ex05
#print axioms BookA.ex07
#print axioms BookA.ex09
#print axioms BookA.ex10_add
#print axioms BookA.ex10
#print axioms BookA.ex11
#print axioms BookA.ex12_counterexample
#print axioms BookA.ex12
#print axioms BookA.ex13
#print axioms BookA.ex14
#print axioms BookA.ex15_strong
#print axioms BookA.ex15
#print axioms BookA.ex16_upper
#print axioms BookA.ex16_sharp
#print axioms BookA.ex03_rpow
#print axioms BookA.ex07_note
#print axioms BookA.ex16
#print axioms BookA.ex02_unscaled
