import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace BookB

-- p.13 | 例1.2.1 三元二次和上界
private theorem three_sum (a b c : ℝ) (h : a+b+c=3) : a*b+b*c+c*a ≤ 3 := by
  linarith only [congrArg (fun x : ℝ => x^2) h, sq_nonneg (a-b), sq_nonneg (b-c),
    sq_nonneg (c-a)]

-- p.13 | 例1.2.1 注中所用的四元二次和上界
private theorem four_sum (a b c d : ℝ) (h : a+b+c+d=4) : a*b+b*c+c*d+d*a ≤ 4 := by
  linarith only [congrArg (fun x : ℝ => x^2) h, sq_nonneg (a+c-(b+d))]

-- p.13 | 例1.2.1 单项下界
private theorem ex121_term (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a-a*b/2 ≤ a/(1+b^2) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (b-1))]

-- p.13 | 例1.2.1 原题完整不等式
theorem ex121 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+b+c=3) :
    3/2 ≤ a/(1+b^2)+b/(1+c^2)+c/(1+a^2) := by
  linarith only [h, three_sum a b c h, ex121_term a b ha hb, ex121_term b c hb hc,
    ex121_term c a hc ha]

-- p.13 | 例1.2.1 注中四元不等式
theorem ex121_note (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h : a+b+c+d=4) :
    2 ≤ a/(1+b^2)+b/(1+c^2)+c/(1+d^2)+d/(1+a^2) := by
  linarith only [h, four_sum a b c d h, ex121_term a b ha hb, ex121_term b c hb hc,
    ex121_term c d hc hd, ex121_term d a hd ha]

-- p.14 | 例1.2.2 单项下界
private theorem ex122_term (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a-b*(a+a*c)/4 ≤ a/(1+b^2*c) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (1-b*c))
    (mul_nonneg hc (sq_nonneg (b-1))))]

-- p.14 | 例1.2.2 原题完整不等式
theorem ex122 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h : a+b+c+d=4) :
    2 ≤ a/(1+b^2*c)+b/(1+c^2*d)+c/(1+d^2*a)+d/(1+a^2*b) := by
  have h3 : a*b*c+b*c*d+c*d*a+d*a*b ≤ 4 := by
    linarith only [congrArg (fun x : ℝ => x^3) h,
      mul_nonneg (show 0 ≤ a+b+c+d by positivity) (sq_nonneg (a+c-(b+d))),
      mul_nonneg (add_nonneg hb hd) (sq_nonneg (a-c)),
      mul_nonneg (add_nonneg ha hc) (sq_nonneg (b-d))]
  linarith only [h, h3, four_sum a b c d h, ex122_term a b c ha hb hc,
    ex122_term b c d hb hc hd, ex122_term c d a hc hd ha, ex122_term d a b hd ha hb]

-- p.14 | 例1.2.3 不限制第四个变量时，取 (1,1,1,-2) 的反例
theorem ex123_negative :
    (1:ℝ)^3/(1^2+1^2) + 1^3/(1^2+1^2) + 1^3/(1^2+(-2)^2) +
      (-2)^3/((-2)^2+1^2) < (1+1+1+(-2))/2 := by
  norm_num

-- p.14 | 例1.2.3 单项下界
private theorem ex123_term (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a-b/2 ≤ a^3/(a^2+b^2) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg hb.le (sq_nonneg (a-b))]

-- p.14 | 例1.2.3 补齐第四个变量后的完整不等式
theorem ex123 (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (a+b+c+d)/2 ≤ a^3/(a^2+b^2)+b^3/(b^2+c^2)+c^3/(c^2+d^2)+d^3/(d^2+a^2) := by
  linarith only [ex123_term a b ha hb, ex123_term b c hb hc,
    ex123_term c d hc hd, ex123_term d a hd ha]

-- p.14 | 例1.2.3 注的单项下界
private theorem ex123_note_term (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a-2*b/3 ≤ a^4/(a^3+2*b^3) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg (show 0 ≤ b*(a+2*b) by positivity) (sq_nonneg (a-b))]

-- p.14 | 例1.2.3 注中四次幂不等式
theorem ex123_note (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (a+b+c+d)/3 ≤ a^4/(a^3+2*b^3)+b^4/(b^3+2*c^3)+c^4/(c^3+2*d^3)+d^4/(d^3+2*a^3) := by
  linarith only [ex123_note_term a b ha hb, ex123_note_term b c hb hc,
    ex123_note_term c d hc hd, ex123_note_term d a hd ha]

-- p.15 | 例1.2.4–1.2.5 两组 AM–GM 的乘积，立方消去根号
private theorem cubic_product (x y z w r : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hw : 0 < w) (h : r^3=x*y^2*z*w^2) :
    9*r ≤ (x+2*y)*(z+2*w) := by
  have h₁ : 27*x*y^2 ≤ (x+2*y)^3 := by
    linarith only [mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ x+8*y by positivity)]
  have h₂ : 27*z*w^2 ≤ (z+2*w)^3 := by
    linarith only [mul_nonneg (sq_nonneg (z-w)) (show 0 ≤ z+8*w by positivity)]
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  by_contra! hf
  have h₄ := pow_lt_pow_left₀ hf (by positivity) (by decide : (3:ℕ) ≠ 0)
  linarith only [h,h₃,h₄]

-- p.15 | 例1.2.4 单项下界，先重排为 a+b+ab
private theorem ex124_term (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a-2*(a+b+a*b)/9 ≤ a^2/(a+2*b^2) := by
  have hsq := Real.sq_sqrt (show 0 ≤ a*b by positivity)
  have hsum : 2*Real.sqrt (a*b) ≤ a+b := by
    by_contra! hlt
    linarith only [hsq, sq_nonneg (a-b),
      mul_pos (sub_pos.mpr hlt) (show 0 < 2*Real.sqrt (a*b) + (a+b) by positivity)]
  have hp := cubic_product a (b^2) (a*b) (Real.sqrt (a*b)) (a*b^2)
    ha (by positivity) (by positivity) (by positivity) (by rw [hsq]; ring)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hp,mul_le_mul_of_nonneg_left hsum (show 0 ≤ a+2*b^2 by positivity)]

-- p.14–15 | 例1.2.4 原题完整不等式
theorem ex124 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a+b+c=3) :
    1 ≤ a^2/(a+2*b^2)+b^2/(b+2*c^2)+c^2/(c+2*a^2) := by
  linarith only [h, three_sum a b c h, ex124_term a b ha hb, ex124_term b c hb hc,
    ex124_term c a hc ha]

-- p.15 | 例1.2.5 单项下界
private theorem ex125_term (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a-2*(b+2*a*b)/9 ≤ a^2/(a+2*b^3) := by
  have hp := cubic_product a (b^3) b (a*b) (a*b^3)
    ha (by positivity) hb (by positivity) (by ring)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hp]

-- p.15 | 例1.2.5 原题完整不等式
theorem ex125 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a+b+c=3) :
    1 ≤ a^2/(a+2*b^3)+b^2/(b+2*c^3)+c^2/(c+2*a^3) := by
  linarith only [h, three_sum a b c h, ex125_term a b ha hb, ex125_term b c hb hc,
    ex125_term c a hc ha]

-- p.15 | 例1.2.6 原题完整不等式
theorem ex126 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+b+c=3) :
    3 ≤ (a+1)/(b^2+1)+(b+1)/(c^2+1)+(c+1)/(a^2+1) := by
  rw [add_comm (b^2), add_comm (c^2), add_comm (a^2)]
  linarith only [h, three_sum a b c h, ex121_term (a+1) b (by positivity) hb,
    ex121_term (b+1) c (by positivity) hc, ex121_term (c+1) a (by positivity) ha]

-- p.15 | 例1.2.6 注一完整不等式
theorem ex126_note1 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h : a+b+c+d=4) :
    4 ≤ (a+1)/(b^2+1)+(b+1)/(c^2+1)+(c+1)/(d^2+1)+(d+1)/(a^2+1) := by
  rw [add_comm (b^2), add_comm (c^2), add_comm (d^2), add_comm (a^2)]
  linarith only [h, four_sum a b c d h, ex121_term (a+1) b (by positivity) hb,
    ex121_term (b+1) c (by positivity) hc, ex121_term (c+1) d (by positivity) hd,
    ex121_term (d+1) a (by positivity) ha]

-- p.16 | 例1.2.6 注二完整不等式
theorem ex126_note2 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h : a+b+c+d=4) :
    2 ≤ 1/(a^2+1)+1/(b^2+1)+1/(c^2+1)+1/(d^2+1) := by
  rw [add_comm (b^2), add_comm (c^2), add_comm (d^2), add_comm (a^2)]
  linarith only [h, ex121_term 1 a (by positivity) ha, ex121_term 1 b (by positivity) hb,
    ex121_term 1 c (by positivity) hc, ex121_term 1 d (by positivity) hd]

-- p.16 | 例1.2.7 单项下界
private theorem ex127_term (b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    1-2*(2*b+c)/9 ≤ 1/(1+2*b^2*c) := by
  have hp := cubic_product 1 (b^2*c) c b (b^2*c) (by positivity) (by positivity) hc hb (by ring)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hp]

-- p.16 | 例1.2.7 原题完整不等式
theorem ex127 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a+b+c=3) :
    1 ≤ 1/(1+2*b^2*c)+1/(1+2*c^2*a)+1/(1+2*a^2*b) := by
  linarith only [h, ex127_term b c hb hc, ex127_term c a hc ha, ex127_term a b ha hb]

-- p.16 | 例1.2.8 所印中间不等式的反例，取 (2,2,0,0)
theorem ex128_wrong_sign :
    (2:ℝ)+2+0+0 = 4 ∧
    (2:ℝ)*2^2*0+2*0^2*0+0*0^2*2+0*2^2*2 < 2*2+2*0+0*0+0*2 := by
  norm_num

-- p.16 | 例1.2.8 单项估计，保留相邻积为零的情形
private theorem ex128_term (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    1+s-(1+s)*t/2 ≤ (1+s)/(1+t^2) := by
  rw [le_div_iff₀ (by positivity : 0 < (1:ℝ)+t^2)]
  have h := mul_nonneg (mul_nonneg (show 0 ≤ 1+s by positivity) ht) (sq_nonneg (t-1))
  linarith only [h]

-- p.16 | 例1.2.8 修正的中间不等式 Q ≤ P，含 P = 0
theorem ex128_direction (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : a+b+c+d = 4) :
    a*b^2*c + b*c^2*d + c*d^2*a + d*a^2*b ≤ a*b+b*c+c*d+d*a := by
  have hp : (a+c)*(b+d) ≤ 4 := by
    linarith only [sq_nonneg ((a+c)-(b+d)), congrArg (fun x : ℝ => x^2) h]
  have h0 : 0 ≤ (a+c)*(b+d) := by positivity
  linarith only [sq_nonneg (a*b+c*d-(b*c+d*a)), mul_nonneg h0 (sub_nonneg.mpr hp)]

-- p.16 | 例1.2.8 原题完整不等式
theorem ex128 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h : a+b+c+d = 4) :
    4 ≤ (1+a*b)/(1+b^2*c^2)+(1+b*c)/(1+c^2*d^2)+
      (1+c*d)/(1+d^2*a^2)+(1+d*a)/(1+a^2*b^2) := by
  rw [← mul_pow b c 2, ← mul_pow c d 2, ← mul_pow d a 2, ← mul_pow a b 2]
  linarith only [ex128_direction a b c d ha hb hc hd h,
    ex128_term (a*b) (b*c) (by positivity) (by positivity),
    ex128_term (b*c) (c*d) (by positivity) (by positivity),
    ex128_term (c*d) (d*a) (by positivity) (by positivity),
    ex128_term (d*a) (a*b) (by positivity) (by positivity)]

-- p.16 | 例1.2.9 单项下界
private theorem ex129_term (a : ℝ) (ha : 0 < a) :
    1/2-a^2/6 ≤ 1/(a^3+2) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg (show 0 ≤ a^2*(a+2) by positivity) (sq_nonneg (a-1))]

-- p.16 | 例1.2.9 原题完整不等式
theorem ex129 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a^2+b^2+c^2=3) :
    1 ≤ 1/(a^3+2)+1/(b^3+2)+1/(c^3+2) := by
  linarith only [h, ex129_term a ha, ex129_term b hb, ex129_term c hc]

-- p.18 | 推论2 两实数列相同而三角不等式严格，取 a = b = (1,-1)
theorem cor2_proportional_counterexample :
    (∃ k : ℝ, 1 = k*1 ∧ -1 = k*(-1)) ∧
    Real.sqrt (((1:ℝ)+(-1))^2+(1+(-1))^2) <
      Real.sqrt (1^2+1^2) + Real.sqrt ((-1)^2+(-1)^2) := by
  refine ⟨⟨1, by norm_num, by norm_num⟩, ?_⟩
  norm_num

-- p.19 | 例2.1.1 原等号条件的反例，取 (1,1,0)
theorem ex211_counterexample :
    ((1:ℝ)^2-1*0)/(2*1^2+1^2+0^2) + (1^2-0*1)/(2*1^2+0^2+1^2) +
      (0^2-1*1)/(2*0^2+1^2+1^2) = 1/6 := by
  norm_num

-- p.19 | 例2.1.1 两个分母为正时单项下界
private theorem ex211_term (a b c : ℝ) (hba : 0 < b^2+a^2) (hca : 0 < c^2+a^2) :
    (1-b^2/(b^2+a^2)-c^2/(c^2+a^2))/2 ≤ (a^2-b*c)/(2*a^2+b^2+c^2) := by
  have hm : 0 < 2*a^2+b^2+c^2 := by linarith only [hba,hca]
  field_simp
  rw [div_le_div_iff₀ (mul_pos (mul_pos hba hca) (by norm_num : (0:ℝ)<2)) hm]
  linarith only [sq_nonneg ((b-c)*(a^2-b*c))]

-- p.19 | 例2.1.1 轮换相加时成对抵消
private theorem ex211_pair (x y : ℝ) (h : 0 < x^2+y^2) :
    x^2/(x^2+y^2)+y^2/(y^2+x^2) = 1 := by
  rw [add_comm (y^2), ← add_div, div_self h.ne']

-- p.19 | 例2.1.1 退化分母的判别
private theorem ex211_zero (x y : ℝ) (h : ¬0 < x^2+y^2) : x=0 ∧ y=0 := by
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]

-- p.19 | 例2.1.1 修正定义域后的完整不等式，含只有一个正分量的情形
theorem ex211 (a b c : ℝ) (h : 0 < a+b+c) :
    0 ≤ (a^2-b*c)/(2*a^2+b^2+c^2)+(b^2-c*a)/(2*b^2+c^2+a^2)+
      (c^2-a*b)/(2*c^2+a^2+b^2) := by
  by_cases hab : 0 < a^2+b^2
  · by_cases hbc : 0 < b^2+c^2
    · by_cases hca : 0 < c^2+a^2
      · have hba : 0 < b^2+a^2 := by rwa [add_comm]
        have hcb : 0 < c^2+b^2 := by rwa [add_comm]
        have hac : 0 < a^2+c^2 := by rwa [add_comm]
        linarith only [ex211_term a b c hba hca, ex211_term b c a hcb hab,
          ex211_term c a b hac hbc, ex211_pair a b hab, ex211_pair b c hbc,
          ex211_pair c a hca]
      · obtain ⟨rfl,rfl⟩ := ex211_zero c a hca
        simp only [zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul, mul_zero,
          sub_zero, add_zero, zero_add, zero_div]
        positivity
    · obtain ⟨rfl,rfl⟩ := ex211_zero b c hbc
      simp only [zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul, mul_zero,
        sub_zero, add_zero, zero_add, zero_div]
      positivity
  · obtain ⟨rfl,rfl⟩ := ex211_zero a b hab
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul, mul_zero,
      sub_zero, add_zero, zero_add, zero_div]
    positivity

-- p.19 | 例2.1.2 单项配方
private theorem ex212_term (x k : ℝ) (hx : 1 ≤ x) :
    2*k*Real.sqrt (x-1) - k^2*x ≤ (x-1)/x := by
  rw [le_div_iff₀ (by linarith : 0 < x)]
  linarith only [sq_nonneg (k*x-Real.sqrt (x-1)), Real.sq_sqrt (sub_nonneg.mpr hx)]

-- p.19 | 例2.1.2 原题完整不等式
theorem ex212 (x y z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (h : 1/x+1/y+1/z=2) :
    Real.sqrt (x-1)+Real.sqrt (y-1)+Real.sqrt (z-1) ≤ Real.sqrt (x+y+z) := by
  have h₁ : (x-1)/x+(y-1)/y+(z-1)/z = 1 := by
    rw [sub_div, sub_div, sub_div, div_self (by linarith : x ≠ 0),
      div_self (by linarith : y ≠ 0), div_self (by linarith : z ≠ 0)]
    linarith only [h]
  have ht : 0 < x+y+z := by linarith
  let k := (Real.sqrt (x-1)+Real.sqrt (y-1)+Real.sqrt (z-1))/(x+y+z)
  have hk : k*(x+y+z) = Real.sqrt (x-1)+Real.sqrt (y-1)+Real.sqrt (z-1) :=
    div_mul_cancel₀ _ ht.ne'
  have h₂ : k^2*(x+y+z) ≤ 1 := by
    linarith only [h₁, congrArg (fun t => k*t) hk, ex212_term x k hx,
      ex212_term y k hy, ex212_term z k hz]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt ht.le, ← hk]
  linarith only [mul_le_mul_of_nonneg_right h₂ ht.le]

-- p.20 | 例2.1.3 错误换元反例，取 (a,b,c)=(1,2,4)
theorem ex213_counterexample :
    (1:ℝ)^3/(1^3+2^3+1*2*4) ≠
      ((4/2)*(1/4))/((4/2)*(1/4)+(2/1)^2+(2/1)*(1/4)) := by
  norm_num

-- p.20 | 例2.1.3 保留原换元 x=b/a, y=c/b, z=a/c 时的正确首项
theorem ex213_substitution (a b c x y z : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : x=b/a) (hy : y=c/b) (hz : z=a/c) :
    a^3/(a^3+b^3+a*b*c) = y*z/(y*z+x^2+x*y) := by
  subst x y z
  field_simp
  ring

-- p.20 | 例2.1.3 修正后的柯西分母恰为分子
theorem ex213_denominator (x y z : ℝ) :
    y*z*(y*z+x^2+x*y) + z*x*(z*x+y^2+y*z) + x*y*(x*y+z^2+z*x) =
      (x*y+y*z+z*x)^2 := by
  ring

-- p.20 | 例2.1.3 用配方写出柯西单项下界
private theorem ex213_term (a b c t : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    2*a^2*c*t-a*c^2*(a^3+b^3+a*b*c) ≤ t^2*(a^3/(a^3+b^3+a*b*c)) := by
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg ha.le (sq_nonneg (a*t-c*(a^3+b^3+a*b*c)))]

-- p.19–20 | 例2.1.3 原题完整不等式，直接使用原变量
theorem ex213 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    1 ≤ a^3/(a^3+b^3+a*b*c)+b^3/(b^3+c^3+a*b*c)+c^3/(c^3+a^3+a*b*c) := by
  let t := a^2*c+b^2*a+c^2*b
  have ht : 0 < t := by unfold t; positivity
  have h₁ := ex213_term a b c t ha hb hc
  have h₂ := ex213_term b c a t hb hc ha
  have h₃ := ex213_term c a b t hc ha hb
  rw [show b*c*a = a*b*c by ring] at h₂
  rw [show c*a*b = a*b*c by ring] at h₃
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  unfold t at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

-- p.20 | 例2.1.4 从平方比较推出两根式之积的下界
private theorem sqrt_prod_lower (x y t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : t^2 ≤ x*y) :
    t ≤ Real.sqrt x*Real.sqrt y := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
  exact h

-- p.20 | 例2.1.4 负号情形的单项估计
private theorem ex214_term (a b c : ℝ) :
    3*c^2/4+(2*b-c)*(2*a-c)/4 ≤
      Real.sqrt (b^2-b*c+c^2)*Real.sqrt (c^2-c*a+a^2) := by
  apply sqrt_prod_lower
  · linarith only [sq_nonneg (b-c), sq_nonneg b, sq_nonneg c]
  · linarith only [sq_nonneg (c-a), sq_nonneg c, sq_nonneg a]
  · linarith only [sq_nonneg (c*(b-a))]

-- p.20 | 例2.1.4 任意实数的完整不等式
theorem ex214 (a b c : ℝ) :
    a^2+b^2+c^2 ≤
      Real.sqrt (b^2-b*c+c^2)*Real.sqrt (c^2-c*a+a^2)+
      Real.sqrt (c^2-c*a+a^2)*Real.sqrt (a^2-a*b+b^2)+
      Real.sqrt (a^2-a*b+b^2)*Real.sqrt (b^2-b*c+c^2) := by
  linarith only [ex214_term a b c, ex214_term b c a, ex214_term c a b]

-- p.20 | 例2.1.4 注中正号情形的单项估计
private theorem ex214_note_term (a b c : ℝ) :
    3*c^2/4+(2*b+c)*(2*a+c)/4 ≤
      Real.sqrt (b^2+b*c+c^2)*Real.sqrt (c^2+c*a+a^2) := by
  apply sqrt_prod_lower
  · linarith only [sq_nonneg (b+c), sq_nonneg b, sq_nonneg c]
  · linarith only [sq_nonneg (c+a), sq_nonneg c, sq_nonneg a]
  · linarith only [sq_nonneg (c*(b-a))]

-- p.20 | 例2.1.4 注中正号情形的完整不等式
theorem ex214_note (a b c : ℝ) :
    (a+b+c)^2 ≤
      Real.sqrt (b^2+b*c+c^2)*Real.sqrt (c^2+c*a+a^2)+
      Real.sqrt (c^2+c*a+a^2)*Real.sqrt (a^2+a*b+b^2)+
      Real.sqrt (a^2+a*b+b^2)*Real.sqrt (b^2+b*c+c^2) := by
  linarith only [ex214_note_term a b c, ex214_note_term b c a, ex214_note_term c a b]

-- p.21 | 例2.1.5 单项下界，a 可以为零
private theorem ex215_term (a B S H : ℝ) (ha : 0 ≤ a) (hB : 0 < B) (hs : S=a^2+B) :
    8*H*a^2*S-4*a*S^2 ≤ H^2*S^2*(a/B) := by
  rw [← mul_div_assoc, le_div_iff₀ hB, hs]
  linarith only [mul_nonneg ha (add_nonneg (sq_nonneg (H*(a^2+B)-4*a*B))
    (mul_nonneg (show 0 ≤ 4*B by positivity) (sq_nonneg (a^2+B-2*a^2))))]

-- p.20–21 | 例2.1.5 修正定义域后的完整不等式，四个分母均正即至少两数为正
theorem ex215 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hA : 0 < b^2+c^2+d^2) (hB : 0 < a^2+c^2+d^2)
    (hC : 0 < a^2+b^2+d^2) (hD : 0 < a^2+b^2+c^2) :
    4/(a+b+c+d) ≤ a/(b^2+c^2+d^2)+b/(a^2+c^2+d^2)+c/(a^2+b^2+d^2)+d/(a^2+b^2+c^2) := by
  let S := a^2+b^2+c^2+d^2
  let H := a+b+c+d
  have hs : 0 < S := by unfold S; linarith only [hA,sq_nonneg a]
  have hh : 0 < H := by
    unfold H
    by_contra! hn
    have h1 : a=0 := by linarith
    have h2 : b=0 := by linarith
    have h3 : c=0 := by linarith
    rw [h1,h2,h3] at hD
    norm_num at hD
  have h₁ := ex215_term a _ S H ha hA (by unfold S; ring)
  have h₂ := ex215_term b _ S H hb hB (by unfold S; ring)
  have h₃ := ex215_term c _ S H hc hC (by unfold S; ring)
  have h₄ := ex215_term d _ S H hd hD (by unfold S; ring)
  rw [div_le_iff₀ hh]
  apply le_of_mul_le_mul_left _ (show 0 < H*S^2 by positivity)
  have hS : H*S*(a^2+b^2+c^2+d^2) = H*S^2 := by unfold S; ring
  have hH : S^2*(a+b+c+d)=H*S^2 := by unfold H; ring
  change H*S^2*4 ≤ H*S^2*(_*H)
  linarith only [h₁,h₂,h₃,h₄,hS,hH]

-- p.21 | 例2.1.6 单项配方
private theorem ex216_term (a b c t : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    6*a*t-9*a*(b+c) ≤ t^2*(a/(b+c)) := by
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg ha.le (sq_nonneg (t-3*(b+c)))]

-- p.21 | 例2.1.6 六变量 Nesbitt 完整不等式
theorem ex216 (a b c d e f : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    3 ≤ a/(b+c)+b/(c+d)+c/(d+e)+d/(e+f)+e/(f+a)+f/(a+b) := by
  generalize htdef : a+b+c+d+e+f=t
  have ht : 0 < t := by rw [← htdef]; positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  have hS : 3*(a*(b+c)+b*(c+d)+c*(d+e)+d*(e+f)+e*(f+a)+f*(a+b)) ≤ t^2 := by
    rw [← htdef]
    linarith only [sq_nonneg (a+d-(b+e)), sq_nonneg (b+e-(c+f)), sq_nonneg (c+f-(a+d))]
  have hT : t*(a+b+c+d+e+f)=t^2 := by rw [htdef]; ring
  linarith only [ex216_term a b c t ha hb hc, ex216_term b c d t hb hc hd,
    ex216_term c d e t hc hd he, ex216_term d e f t hd he hf,
    ex216_term e f a t he hf ha, ex216_term f a b t hf ha hb, hS,hT]

-- p.22 | 例2.1.7 截取任意两项的平方和
private theorem pair_sq_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    (i j : ι) (hij : i ≠ j) : a i^2+a j^2 ≤ ∑ k, a k^2 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => (a k)^2)
    (Finset.subset_univ ({i,j} : Finset ι)) (by intros; positivity)
  simpa [hij] using h

-- p.21–22 | 例2.1.7 任意有限实数列、任意不同下标的完整不等式
theorem ex217 {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℝ)
    (i j : ι) (hij : i ≠ j) (ha : ∑ k, a k^2 = 1) (hb : ∑ k, b k^2 = 1) :
    (a i*b j-a j*b i)^2 ≤ 2*|(∑ k, a k*b k)-1| := by
  have h1 := pair_sq_le_sum a i j hij
  rw [ha] at h1
  have h2 := pair_sq_le_sum (fun k => b k-a k) i j hij
  have h3 : ∑ k, (b k-a k)^2 = 2*(1-∑ k, a k*b k) := by
    calc
      _ = ∑ k, (a k^2+b k^2-2*(a k*b k)) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ha, hb]
        ring
  calc
    _ ≤ (a i^2+a j^2)*((b i-a i)^2+(b j-a j)^2) := by
      linarith only [sq_nonneg (a i*(b i-a i)+a j*(b j-a j))]
    _ ≤ 1*((b i-a i)^2+(b j-a j)^2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ _ := by
      rw [one_mul]
      apply h2.trans
      dsimp only
      rw [h3, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)

-- p.22 | 例2.1.8 内层平方根的线性下界
private theorem ex218_inner (a b c : ℝ) (h : a+b+c=3) :
    (2-Real.sqrt 2)*a+3*Real.sqrt 2 ≤ 2*(a+Real.sqrt (b^2+c^2)) := by
  have hq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h₁ : Real.sqrt 2*(b+c) ≤ 2*Real.sqrt (b^2+c^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, hq, Real.sq_sqrt (by positivity)]
    linarith only [sq_nonneg (b-c)]
  linarith only [h₁, congrArg (fun t => Real.sqrt 2*t) h]

-- p.22 | 例2.1.8 两组一次式乘积的下界
private theorem ex218_product (r t x y : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (r*x*y+t)^2 ≤ (r*x^2+t)*(r*y^2+t) := by
  linarith only [mul_nonneg (mul_nonneg hr ht) (sq_nonneg (x-y))]

-- p.22 | 例2.1.8 外层两个根式的乘积
private theorem ex218_pair (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a+b+c=3) :
    (2-Real.sqrt 2)*Real.sqrt a*Real.sqrt b+3*Real.sqrt 2 ≤
      2*Real.sqrt (a+Real.sqrt (b^2+c^2))*Real.sqrt (b+Real.sqrt (c^2+a^2)) := by
  have hr : 0 ≤ 2-Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hp := ex218_product _ (3*Real.sqrt 2) (Real.sqrt a) (Real.sqrt b) hr (by positivity)
  rw [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le] at hp
  have hp' := hp.trans (mul_le_mul (ex218_inner a b c h) (ex218_inner b c a (by linarith))
    (by positivity) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith only [hp']

-- p.22 | 例2.1.8 辅助不等式
private theorem ex218_aux (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^2+y^2 ≤ Real.sqrt ((x^2)^2+(y^2)^2)+(2-Real.sqrt 2)*x*y := by
  have hq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hr : 0 ≤ 2-Real.sqrt 2 := by nlinarith
  rw [← sub_le_iff_le_add]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  linarith only [congrArg (fun t => t*x^2*y^2) hq,
    mul_nonneg (mul_nonneg (mul_nonneg hr hx) hy) (sq_nonneg (x-y))]

-- p.22 | 例2.1.8 辅助不等式代入两个平方根
private theorem ex218_aux_sqrt (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a+b ≤ Real.sqrt (a^2+b^2)+(2-Real.sqrt 2)*Real.sqrt a*Real.sqrt b := by
  have h := ex218_aux (Real.sqrt a) (Real.sqrt b) (by positivity) (by positivity)
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le] at h
  exact h

-- p.22 | 例2.1.8 原题完整不等式
theorem ex218 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a+b+c=3) :
    3*Real.sqrt (Real.sqrt 2+1) ≤ Real.sqrt (a+Real.sqrt (b^2+c^2))+
      Real.sqrt (b+Real.sqrt (c^2+a^2))+Real.sqrt (c+Real.sqrt (a^2+b^2)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [h, ex218_pair a b c ha hb h, ex218_pair b c a hb hc (by linarith),
    ex218_pair c a b hc ha (by linarith), ex218_aux_sqrt a b ha hb,
    ex218_aux_sqrt b c hb hc, ex218_aux_sqrt c a hc ha,
    Real.sq_sqrt (show 0 ≤ a+Real.sqrt (b^2+c^2) by positivity),
    Real.sq_sqrt (show 0 ≤ b+Real.sqrt (c^2+a^2) by positivity),
    Real.sq_sqrt (show 0 ≤ c+Real.sqrt (a^2+b^2) by positivity)]

-- p.22–23 | 例2.1.9 原题完整不等式，通分后直接利用 abc = 1
theorem ex219 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a*b*c=1) :
    1 ≤ 1/(a^2+a+1)+1/(b^2+b+1)+1/(c^2+c+1) := by
  have he := congrArg (fun t : ℝ => t*(1+(1+a)*(1+b)*(1+c))) h
  dsimp only at he
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linear_combination he + sq_nonneg (a-b)/2 + sq_nonneg (b-c)/2 + sq_nonneg (c-a)/2

end BookB

namespace BookB

-- p.15 | 例1.2.4 注一，条件改为 ab+bc+ca=3 的完整不等式
theorem ex124_note1 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a*b+b*c+c*a=3) :
    1 ≤ a^2/(a+2*b^2)+b^2/(b+2*c^2)+c^2/(c+2*a^2) := by
  have hs : 3 ≤ a+b+c := by
    by_contra! hlt
    linarith only [h, sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a),
      mul_pos (sub_pos.mpr hlt) (show 0 < 3+(a+b+c) by positivity)]
  linarith only [h, hs, ex124_term a b ha hb, ex124_term b c hb hc, ex124_term c a hc ha]

-- p.15 | 例1.2.4 注二，保留根式的单项下界
private theorem ex124_radical_term (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a-2*(a*b+2*Real.sqrt a*Real.sqrt b)/9 ≤ a^2/(a+2*b^2) := by
  have hp := cubic_product a (b^2) (a*b) (Real.sqrt a*Real.sqrt b) (a*b^2)
    ha (by positivity) (by positivity) (by positivity)
    (by rw [mul_pow (Real.sqrt a), Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]; ring)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hp]

-- p.15 | 例1.2.4 注二，条件改为三个平方根之和为三的完整不等式
theorem ex124_note2 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : Real.sqrt a+Real.sqrt b+Real.sqrt c=3) :
    1 ≤ a^2/(a+2*b^2)+b^2/(b+2*c^2)+c^2/(c+2*a^2) := by
  have h1 : a+b+c+2*(Real.sqrt a*Real.sqrt b+Real.sqrt b*Real.sqrt c+
      Real.sqrt c*Real.sqrt a)=9 := by
    linarith only [congrArg (fun t : ℝ => t^2) h, Real.sq_sqrt ha.le,
      Real.sq_sqrt hb.le, Real.sq_sqrt hc.le]
  have h2 : 3 ≤ a+b+c := by
    linarith only [h1, three_sum _ _ _ h]
  have h3 : a+b+c ≤ 9 := by
    linarith only [h1, show 0 ≤ Real.sqrt a*Real.sqrt b+Real.sqrt b*Real.sqrt c+
      Real.sqrt c*Real.sqrt a by positivity]
  have h4 : 3*(a*b+b*c+c*a) ≤ (a+b+c)^2 := by
    linarith only [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]
  have h5 := mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 27-2*(a+b+c) by linarith only [h3])
  linarith only [h1,h4,h5, ex124_radical_term a b ha hb, ex124_radical_term b c hb hc,
    ex124_radical_term c a hc ha]

-- p.19 | 例2.1.1 等号必要条件，单项不取等时严格
private theorem ex211_strict (a b c : ℝ) (hba : 0 < b^2+a^2) (hca : 0 < c^2+a^2)
    (hne : (b-c)*(a^2-b*c) ≠ 0) :
    (1-b^2/(b^2+a^2)-c^2/(c^2+a^2))/2 < (a^2-b*c)/(2*a^2+b^2+c^2) := by
  have hm : 0 < 2*a^2+b^2+c^2 := by linarith only [hba,hca]
  field_simp
  rw [div_lt_div_iff₀ (mul_pos (mul_pos hba hca) (by norm_num : (0:ℝ)<2)) hm]
  linarith only [sq_pos_of_ne_zero hne]

-- p.19 | 例2.1.1 取等时至少两数非零
private theorem ex211_nondegenerate (a b c : ℝ) (h : 0 < a+b+c)
    (he : (a^2-b*c)/(2*a^2+b^2+c^2)+(b^2-c*a)/(2*b^2+c^2+a^2)+
      (c^2-a*b)/(2*c^2+a^2+b^2)=0) : 0 < a^2+b^2 := by
  by_contra hn
  obtain ⟨rfl,rfl⟩ := ex211_zero a b hn
  have hc : 0 < c := by linarith
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul, mul_zero,
    sub_zero, add_zero, zero_add, zero_div] at he
  exact (show 0 < c^2/(2*c^2) by positivity).ne' he

-- p.19 | 例2.1.1 取等时每一对分量相等
private theorem ex211_same (a b c : ℝ) (h : 0 < a+b+c)
    (he : (a^2-b*c)/(2*a^2+b^2+c^2)+(b^2-c*a)/(2*b^2+c^2+a^2)+
      (c^2-a*b)/(2*c^2+a^2+b^2)=0) : a=b := by
  have hab := ex211_nondegenerate a b c h he
  have hbc := ex211_nondegenerate b c a (by linarith only [h]) (by linarith only [he])
  have hca := ex211_nondegenerate c a b (by linarith only [h]) (by linarith only [he])
  have hba : 0 < b^2+a^2 := by rwa [add_comm]
  have hcb : 0 < c^2+b^2 := by rwa [add_comm]
  have hac : 0 < a^2+c^2 := by rwa [add_comm]
  have h1 : (a-b)*(c^2-a*b)=0 := by
    by_contra hn
    linarith only [he, ex211_term a b c hba hca, ex211_term b c a hcb hab,
      ex211_strict c a b hac hbc hn, ex211_pair a b hab, ex211_pair b c hbc,
      ex211_pair c a hca]
  have h2 : (b-c)*(a^2-b*c)=0 := by
    by_contra hn
    linarith only [he, ex211_strict a b c hba hca hn, ex211_term b c a hcb hab,
      ex211_term c a b hac hbc, ex211_pair a b hab, ex211_pair b c hbc,
      ex211_pair c a hca]
  by_contra hn
  have hab' := sub_ne_zero.mpr hn
  have hc := (mul_eq_zero.mp h1).resolve_left hab'
  rcases mul_eq_zero.mp h2 with he' | he'
  · have hbc' := sub_eq_zero.mp he'
    subst c
    have h0 : b*(a-b)=0 := by linarith only [hc]
    have hb := (mul_eq_zero.mp h0).resolve_right hab'
    rw [hb] at hbc
    norm_num at hbc
  · have h0 : (a-c)*(a+b+c)=0 := by linarith only [hc,he']
    have hac' := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right h.ne')
    subst c
    have h0' : a*(a-b)=0 := by linarith only [hc]
    have ha := (mul_eq_zero.mp h0').resolve_right hab'
    rw [ha] at hac
    norm_num at hac

-- p.19 | 例2.1.1 修正后的完整等号条件
theorem ex211_equality (a b c : ℝ) (h : 0 < a+b+c) :
    (a^2-b*c)/(2*a^2+b^2+c^2)+(b^2-c*a)/(2*b^2+c^2+a^2)+
      (c^2-a*b)/(2*c^2+a^2+b^2)=0 ↔ a=b ∧ b=c ∧ 0 < a := by
  constructor
  · intro he
    have h1 := ex211_same a b c h he
    have h2 := ex211_same b c a (by linarith only [h]) (by linarith only [he])
    exact ⟨h1,h2,by linarith only [h,h1,h2]⟩
  · rintro ⟨rfl,rfl,_⟩
    simp [pow_two]

end BookB

-- 对每项公开声明检查全部传递公理依赖。

#print axioms BookB.ex121
#print axioms BookB.ex121_note
#print axioms BookB.ex122
#print axioms BookB.ex123_negative
#print axioms BookB.ex123
#print axioms BookB.ex123_note
#print axioms BookB.ex124
#print axioms BookB.ex125
#print axioms BookB.ex126
#print axioms BookB.ex126_note1
#print axioms BookB.ex126_note2
#print axioms BookB.ex127
#print axioms BookB.ex128_wrong_sign
#print axioms BookB.ex128_direction
#print axioms BookB.ex128
#print axioms BookB.ex129
#print axioms BookB.cor2_proportional_counterexample
#print axioms BookB.ex211_counterexample
#print axioms BookB.ex211
#print axioms BookB.ex212
#print axioms BookB.ex213_counterexample
#print axioms BookB.ex213_substitution
#print axioms BookB.ex213_denominator
#print axioms BookB.ex213
#print axioms BookB.ex214
#print axioms BookB.ex214_note
#print axioms BookB.ex215
#print axioms BookB.ex216
#print axioms BookB.ex217
#print axioms BookB.ex218
#print axioms BookB.ex219
#print axioms BookB.ex124_note1
#print axioms BookB.ex124_note2
#print axioms BookB.ex211_equality
