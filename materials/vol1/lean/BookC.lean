import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace BookC

set_option maxHeartbeats 1600000

private lemma tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (s t : ℝ) :
    x * (2*s*t - t^2*y) ≤ s^2 * (x / y) := by
  rw [← mul_div_assoc, le_div_iff₀ hy]
  linarith only [mul_nonneg hx (sq_nonneg (s-t*y))]

-- p.23 | 例2.1.10 整题，三角形三边的循环分式
theorem ex2110 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : a < b+c) (h2 : b < c+a) (h3 : c < a+b) :
    1 ≤ a/(3*a-b+c) + b/(3*b-c+a) + c/(3*c-a+b) := by
  have hterm (x y z : ℝ) (h : 0 < 3*x-y+z) (g : 0 < x+y-z) :
      (x+y-z)*(2*(a+b+c)-(3*x-y+z)) ≤
      (a+b+c)^2 * (4*(x/(3*x-y+z))-1) := by
    have e : 4*(x/(3*x-y+z))-1 = (x+y-z)/(3*x-y+z) := by
      field_simp
      ring
    rw [e]
    simpa using tangent g.le h (a+b+c) 1
  apply le_of_mul_le_mul_left _ (show 0 < (a+b+c)^2 by positivity)
  linarith only [hterm a b c (by linarith) (by linarith),
    hterm b c a (by linarith) (by linarith), hterm c a b (by linarith) (by linarith)]

-- p.23 | 例2.1.11 校正的柯西上界，权数 1/3 且第二括号只取一次
theorem ex2111_cauchy (x y z : ℝ) :
    (x+y+z)^2 ≤ (1/6+1/4+1/3)*(6*x^2+4*y^2+3*z^2) := by
  linarith only [sq_nonneg (3*x-2*y), sq_nonneg (2*x-z), sq_nonneg (4*y-3*z)]

-- p.24 | 例2.1.11 排序后的上界方向
theorem ex2111_upper (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hs : a+b+c = 3) : 59*a^2+27*b^2+9*c^2 ≤ 95 := by
  have h := mul_nonneg (show 0 ≤ a+b by linarith) (sub_nonneg.mpr hbc)
  have g := mul_nonneg ha.le (sub_nonneg.mpr hab)
  have he : (a+b+c)^2 = 9 := by rw [hs]; norm_num
  have hl := mul_nonneg (show 0 ≤ 1-a by linarith) (show 0 ≤ 1+a by linarith)
  linarith only [he, h, g, hl]

-- p.24 | 例2.1.11 整题，三个平方根之和不超过 9
theorem ex2111 (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hs : a+b+c = 3) :
    Real.sqrt (3*a^2+1) + Real.sqrt (5*a^2+3*b^2+1) +
    Real.sqrt (7*a^2+5*b^2+3*c^2+1) ≤ 9 := by
  have h := ex2111_cauchy (Real.sqrt (3*a^2+1)) (Real.sqrt (5*a^2+3*b^2+1))
    (Real.sqrt (7*a^2+5*b^2+3*c^2+1))
  rw [Real.sq_sqrt (by positivity : 0 ≤ 3*a^2+1),
    Real.sq_sqrt (by positivity : 0 ≤ 5*a^2+3*b^2+1),
    Real.sq_sqrt (by positivity : 0 ≤ 7*a^2+5*b^2+3*c^2+1)] at h
  have aux (x : ℝ) (hx : x^2 ≤ 81) : x ≤ 9 := by nlinarith
  apply aux
  linarith only [h, ex2111_upper a b c ha hab hbc hs]

-- p.24 | 例2.1.12 修正通分中的 b+c
theorem ex2112_fraction (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a*c/(b*(b+c)) = a^2*c^2/(a*b*c*(b+c)) := by
  field_simp
  ring

-- p.24 | 例2.1.12 整题，循环分式比较
theorem ex2112 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a+b+c = 1) :
    (1+a)/(1-a)+(1+b)/(1-b)+(1+c)/(1-c) ≤ 2*a/b+2*b/c+2*c/a := by
  let t := 2*(a*b+b*c+c*a)/3
  have ht : 0 < t := by dsimp [t]; positivity
  have hterm (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs' : x+y+z=1) :
      x*z*(2*t-y*(y+z)) ≤ t^2 * (x/y - ((1+x)/(1-x)-1)/2) := by
    have e : x/y - ((1+x)/(1-x)-1)/2 = x*z/(y*(y+z)) := by
      rw [show 1-x = y+z by linarith, show 1+x = 2*x+(y+z) by linarith]
      field_simp
      ring
    rw [e]
    simpa using tangent (show 0 ≤ x*z by positivity) (show 0 < y*(y+z) by positivity) t 1
  have h1 := hterm a b c ha hb hc hs
  have h2 := hterm b c a hb hc ha (by linarith)
  have h3 := hterm c a b hc ha hb (by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
  have h4 : 3*t^2/2 ≤ a*c*(2*t-b*(b+c))+b*a*(2*t-c*(c+a))+c*b*(2*t-a*(a+b)) := by
    dsimp [t]
    linarith only [sq_nonneg (a*b-b*c), sq_nonneg (b*c-c*a), sq_nonneg (c*a-a*b)]
  rw [mul_div_assoc 2 a b, mul_div_assoc 2 b c, mul_div_assoc 2 c a]
  linarith only [h1,h2,h3,h4]

-- p.24 | 例2.1.13（1）柯西后整理系数，删除多余的 10
theorem ex2113_linear (x y z : ℝ) :
    (x^2+y^2+z^2)*(10*(2*x+2*y+z)/3-6*(x+y-z)) =
    (x^2+y^2+z^2)*(2*x+2*y+28*z)/3 := by ring

-- p.25 | 例2.1.13（2）校正三次多项式的因式分解
theorem ex2113_factor (u : ℝ) :
    (9+2*u)*(8-4*u+u^2) = 100+(u+2)^2*(2*u-7) := by ring

private lemma ex2113_bound (x y z t : ℝ) (ht : 0 ≤ t)
    (hn : x^2+y^2+z^2 = 9*t^2) (hxy : 2*x*y ≤ 7*t^2) :
    2*t^2*(x+y+z) - x*y*z ≤ 10*t^3 := by
  have he := congrArg (fun d : ℝ => d * ((2*t^2)^2+(2*t^2-x*y)^2)) hn
  dsimp only at he
  have hsq : (2*t^2*(x+y+z)-x*y*z)^2 ≤ (10*t^3)^2 := by
    linarith only [he, sq_nonneg ((x+y)*(2*t^2-x*y)-2*t^2*z),
      mul_nonneg (sq_nonneg (x*y+2*t^2)) (sub_nonneg.mpr hxy)]
  exact le_of_sq_le_sq hsq (by positivity)

-- p.25 | 例2.1.13（2）整题，右端三次项写成平方和乘其平方根
theorem ex2113_real (x y z : ℝ) :
    6*(x+y+z)*(x^2+y^2+z^2) ≤
    27*x*y*z + 10*(x^2+y^2+z^2)*Real.sqrt (x^2+y^2+z^2) := by
  let t := Real.sqrt (x^2+y^2+z^2)/3
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hn : x^2+y^2+z^2 = 9*t^2 := by
    dsimp [t]
    linarith only [Real.sq_sqrt (by positivity : 0 ≤ x^2+y^2+z^2)]
  have hh : 2*t^2*(x+y+z) - x*y*z ≤ 10*t^3 := by
    by_cases hxy : 2*x*y ≤ 7*t^2
    · exact ex2113_bound x y z t ht hn hxy
    by_cases hyz : 2*y*z ≤ 7*t^2
    · linarith only [ex2113_bound y z x t ht (by linarith only [hn]) hyz]
    have hzx : 2*z*x ≤ 7*t^2 := by
      linarith only [hn,hxy,hyz,sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x),sq_nonneg t]
    linarith only [ex2113_bound z x y t ht (by linarith only [hn]) hzx]
  have e : Real.sqrt (x^2+y^2+z^2) = 3*t := by dsimp [t]; ring
  rw [e,hn]
  linarith only [hh]

-- p.24 | 例2.1.13（1）整题，利用第二问将 z 变号，甚至对任意实数成立
theorem ex2113_first (x y z : ℝ) :
    6*(x+y-z)*(x^2+y^2+z^2)+27*x*y*z ≤
    10*(x^2+y^2+z^2)*Real.sqrt (x^2+y^2+z^2) := by
  have h := ex2113_real x y (-z)
  rw [neg_sq] at h
  linarith only [h]

-- p.25 | 例2.1.13（2）反例，k = -1 不能取等
theorem ex2113_negative_k : 2*((1:ℝ)-2-2) < 1*(-2)*(-2)+10 := by norm_num

-- p.26 | 例2.1.15 末式补系数 2
theorem ex2115_factor (m n p : ℝ) :
    3*(m^2+n^2+p^2)^2-(m^4+n^4+p^4)-2*((m^2+n*p)^2+(n^2+p*m)^2+(p^2+m*n)^2) =
    2*(m^2*(n-p)^2+n^2*(p-m)^2+p^2*(m-n)^2) := by ring

-- p.27 | 例2.1.16 通分后的非负分解，使用三对循环项
theorem ex2116_factor (a b c : ℝ) :
    let S := a^2+b^2+c^2
    let P := a*b+b*c+c*a
    let Q := a*b*(a+b)+b*c*(b+c)+c*a*(c+a)
    S*Q+10*a*b*c*S+20*a*b*c*P-2*P*Q =
      a*b*(a+b)*(a-b)^2+b*c*(b+c)*(b-c)^2+c*a*(c+a)*(c-a)^2+6*a*b*c*(S+3*P) := by
  dsimp only
  ring

private lemma radical_term {x d : ℝ} (hx : 0 < x) (hd : 0 < d) (t : ℝ) (ht : 0 < t) :
    3*x*t^2 ≤ 2*t^3*(x/Real.sqrt d) + x*d := by
  have hr : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have he : x*Real.sqrt d*((Real.sqrt d)^2) = x*Real.sqrt d*d := by rw [Real.sq_sqrt hd.le]
  rw [← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ hr]
  linarith only [he, mul_nonneg (show 0 ≤ x*(2*t+Real.sqrt d) by positivity)
    (sq_nonneg (t-Real.sqrt d))]

private lemma radical_sum (a b c u v w : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h : a*u+b*v+c*w ≤ (a+b+c)^3) :
    1 ≤ a/Real.sqrt u+b/Real.sqrt v+c/Real.sqrt w := by
  have hs : 0 < a+b+c := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < 2*(a+b+c)^3 by positivity)
  linarith only [h, radical_term ha hu _ hs, radical_term hb hv _ hs, radical_term hc hw _ hs]

-- p.28 | 例2.2.1 整题，三项根式不等式
theorem ex221 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    1 ≤ a/Real.sqrt (a^2+8*b*c)+b/Real.sqrt (b^2+8*a*c)+c/Real.sqrt (c^2+8*a*b) := by
  apply radical_sum _ _ _ _ _ _ ha hb hc (by positivity) (by positivity) (by positivity)
  linarith only [mul_nonneg ha.le (sq_nonneg (b-c)), mul_nonneg hb.le (sq_nonneg (c-a)),
    mul_nonneg hc.le (sq_nonneg (a-b))]

-- p.31 | 例2.2.1 另证修正，三个被求均值的项都使用 b
theorem ex221_amgm (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    3*b/(a+b+c) ≤ b/Real.sqrt (b^2+8*a*c) + b/Real.sqrt (b^2+8*a*c) +
      b*(b^2+8*a*c)/(a+b+c)^3 := by
  have hs : 0 < a+b+c := by positivity
  have he : 3*b/(a+b+c) = 3*b*(a+b+c)^2/(a+b+c)^3 := by field_simp; ring
  rw [he, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ (by positivity)]
  linarith only [radical_term hb (show 0 < b^2+8*a*c by positivity) _ hs]

-- p.31 | 例2.2.1 另证原式的反例，取 (2,1,1)
theorem ex221_counter :
    (2:ℝ)/Real.sqrt 17+1/Real.sqrt 17+2*17/4^3 < 3*2/4 := by
  have h : 4 < Real.sqrt 17 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 17), Real.sqrt_nonneg 17]
  rw [← add_div, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
  linarith only [h]

-- p.29 | 例2.2.2 第一问整题
theorem ex222_first (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a*b*c = 1) :
    1 ≤ a/Real.sqrt (7+b+c)+b/Real.sqrt (7+c+a)+c/Real.sqrt (7+a+b) := by
  apply radical_sum _ _ _ _ _ _ ha hb hc (by positivity) (by positivity) (by positivity)
  have hs : 3 ≤ a+b+c := by
    by_contra! hh
    have hlt := pow_lt_pow_left₀ hh (by positivity) (by norm_num : (3:ℕ) ≠ 0)
    linarith only [hlt,habc,mul_nonneg ha.le (sq_nonneg (b-c)),
      mul_nonneg hb.le (sq_nonneg (a-c)),mul_nonneg hc.le (sq_nonneg (a-b)),
      mul_nonneg (show 0 ≤ a+b+c by positivity)
        (show 0 ≤ (a-b)^2+(b-c)^2+(c-a)^2 by positivity)]
  linarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a),
    mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ (a+b+c)^2+7*(a+b+c)/3 by positivity)]

-- p.29 | 例2.2.2 第二问整题
theorem ex222_second (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a*b*c = 1) :
    1 ≤ a/Real.sqrt (7+b^2+c^2)+b/Real.sqrt (7+c^2+a^2)+c/Real.sqrt (7+a^2+b^2) := by
  apply radical_sum _ _ _ _ _ _ ha hb hc (by positivity) (by positivity) (by positivity)
  have hs : 3 ≤ a+b+c := by
    by_contra! hh
    have hlt := pow_lt_pow_left₀ hh (by positivity) (by norm_num : (3:ℕ) ≠ 0)
    linarith only [hlt,habc,mul_nonneg ha.le (sq_nonneg (b-c)),
      mul_nonneg hb.le (sq_nonneg (a-c)),mul_nonneg hc.le (sq_nonneg (a-b)),
      mul_nonneg (show 0 ≤ a+b+c by positivity)
        (show 0 ≤ (a-b)^2+(b-c)^2+(c-a)^2 by positivity)]
  have hf : 0 ≤ 2*(a+b+c)^2+6*(a+b+c)-3 := by linarith [sq_nonneg (a+b+c)]
  linarith only [habc, mul_nonneg (sub_nonneg.mpr hs) hf,
    mul_nonneg (show 0 ≤ a+b+c by positivity)
      (show 0 ≤ (a-b)^2+(b-c)^2+(c-a)^2 by positivity)]

private lemma powstep {x y k : ℝ} (hx : 0 < x) (hy : 0 < y) (hk : 1 ≤ k) :
    x-y ≤ x^(k+1)/y^k-x^k/y^(k-1) := by
  have hp : 0 ≤ (x-y)*((x/y)^k-1) := by
    rcases le_total x y with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (Real.rpow_le_one (by positivity) ((div_le_one hy).mpr h) (by linarith)))
    · exact mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr (Real.one_le_rpow ((one_le_div hy).mpr h) (by linarith)))
  rw [Real.div_rpow hx.le hy.le] at hp
  rw [Real.rpow_add_one hx.ne', Real.rpow_sub_one hy.ne', div_div_eq_mul_div]
  rw [mul_comm (x^k) x, mul_div_assoc, mul_comm (x^k) y, mul_div_assoc]
  linarith only [hp]

-- p.30 | 例2.2.3 整题，含 k=1 和全部实数 k≥1
theorem ex223 (a b c k : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hk : 1 ≤ k) :
    a^k/b^(k-1)+b^k/c^(k-1)+c^k/a^(k-1) ≤
      a^(k+1)/b^k+b^(k+1)/c^k+c^(k+1)/a^k := by
  linarith only [powstep ha hb hk, powstep hb hc hk, powstep hc ha hk]

-- p.31 | 例2.2.10 原条件允许 (2,1,1)，此时第一分母为零
theorem ex2210_boundary :
    3*max (2^2 : ℝ) (max (1^2) (1^2)) ≤ 2*(2^2+1^2+1^2) ∧
    Real.sqrt (2*1^2+2*1^2-2^2) = 0 := by norm_num [max_def]

-- p.32 | 例2.2.10 校正恒等分解，立方和项的系数为 1
theorem ex2210_factor (a b c : ℝ) :
    (a+b+c)^3-3*(a*(2*b^2+2*c^2-a^2)+b*(2*c^2+2*a^2-b^2)+c*(2*a^2+2*b^2-c^2)) =
    3*(a*b*c-(a-b+c)*(b-c+a)*(c-a+b))+(a^3+b^3+c^3-3*a*b*c) := by ring

-- p.32 | 例2.2.10 首项非负，不要求三边组成三角形
theorem ex2210_schur (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 ≤ a*b*c-(a-b+c)*(b-c+a)*(c-a+b) := by
  have aux (x y z : ℝ) (hz : 0 < z) (hx : z ≤ x) (hy : z ≤ y) :
      0 ≤ x*y*z-(x-y+z)*(y-z+x)*(z-x+y) := by
    linarith only [mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ x+y-z by linarith),
      mul_nonneg (mul_nonneg hz.le (sub_nonneg.mpr hx)) (sub_nonneg.mpr hy)]
  rcases le_total c a with ca|ac
  · rcases le_total c b with cb|bc
    · exact aux a b c hc ca cb
    · linarith only [aux c a b hb bc (bc.trans ca)]
  · rcases le_total a b with ab|ba
    · linarith only [aux b c a ha ab ac]
    · linarith only [aux c a b hb (ba.trans ac) ba]

-- p.32 | 例2.2.10 整题，严格限制最大平方以排除零分母
theorem ex2210 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : 3*max (a^2) (max (b^2) (c^2)) < 2*(a^2+b^2+c^2)) :
    Real.sqrt 3 ≤ a/Real.sqrt (2*b^2+2*c^2-a^2)+b/Real.sqrt (2*c^2+2*a^2-b^2)+
      c/Real.sqrt (2*a^2+2*b^2-c^2) := by
  have hu : 0 < 2*b^2+2*c^2-a^2 := by
    linarith only [hm, le_max_left (a^2) (max (b^2) (c^2))]
  have hv : 0 < 2*c^2+2*a^2-b^2 := by
    linarith only [hm, le_max_right (a^2) (max (b^2) (c^2)), le_max_left (b^2) (c^2)]
  have hw : 0 < 2*a^2+2*b^2-c^2 := by
    linarith only [hm, le_max_right (a^2) (max (b^2) (c^2)), le_max_right (b^2) (c^2)]
  have hsum : 3*(a*(2*b^2+2*c^2-a^2)+b*(2*c^2+2*a^2-b^2)+c*(2*a^2+2*b^2-c^2))
      ≤ (a+b+c)^3 := by
    linarith only [ex2210_factor a b c, ex2210_schur a b c ha hb hc,
      mul_nonneg (show 0 ≤ a+b+c by positivity)
        (show 0 ≤ (a-b)^2+(b-c)^2+(c-a)^2 by positivity)]
  let t := (a+b+c)*Real.sqrt 3/3
  have ht : 0 < t := by dsimp [t]; positivity
  have he : 3*t^2 = (a+b+c)^2 := by
    dsimp [t]
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  have he' : t*Real.sqrt 3 = a+b+c := by
    dsimp [t]
    linarith only [congrArg (fun x : ℝ => (a+b+c)*x) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]
  have hL : (2*t^3)*Real.sqrt 3 = 2*t^2*(a+b+c) := by
    calc
      _ = 2*t^2*(t*Real.sqrt 3) := by ring
      _ = _ := by rw [he']
  have hT : 3*t^2*(a+b+c) = (a+b+c)^3 := by rw [he]; ring
  apply le_of_mul_le_mul_left _ (show 0 < 2*t^3 by positivity)
  linarith only [hsum,hL,hT,radical_term ha hu _ ht, radical_term hb hv _ ht,
    radical_term hc hw _ ht]

private lemma param3 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a*b*c=1) :
    ∃ m n p : ℝ, 0 < m ∧ 0 < n ∧ 0 < p ∧
      a=n*p/m^2 ∧ b=p*m/n^2 ∧ c=m*n/p^2 := by
  have root (x : ℝ) (hx : 0 < x) : ∃ m : ℝ, 0 < m ∧ m^3 = 1/x := by
    refine ⟨(1/x)^((↑(3:ℕ) : ℝ)⁻¹), by positivity, ?_⟩
    exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  obtain ⟨m,hm,hm3⟩ := root a ha
  obtain ⟨n,hn,hn3⟩ := root b hb
  obtain ⟨p,hp,hp3⟩ := root c hc
  have he : (m*n*p)^3 = 1 := by
    rw [mul_pow, mul_pow, hm3,hn3,hp3, one_div, one_div, one_div,
      ← mul_inv, ← mul_inv, h, inv_one]
  have hprod : m*n*p=1 := by
    have hf : (m*n*p-1)*((m*n*p)^2+m*n*p+1) = 0 := by linarith only [he]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (by positivity))
  have step (x u v w : ℝ) (hu : 0 < u) (h3 : u^3=1/x) (hx : 0 < x) (hg : u*v*w=1) :
      x=v*w/u^2 := by
    rw [eq_div_iff (by positivity : u^2 ≠ 0)]
    apply mul_right_cancel₀ hu.ne'
    have he' := (eq_div_iff hx.ne').mp h3
    linarith only [he',hg]
  exact ⟨m,n,p,hm,hn,hp,step a m n p hm hm3 ha hprod,
    step b n p m hn hn3 hb (by linarith only [hprod]),
    step c p m n hp hp3 hc (by linarith only [hprod])⟩

private lemma engelTerm {x : ℝ} (hx : 0 < x) (y t : ℝ) :
    2*t*y-x ≤ t^2*(y^2/x) := by
  rw [← mul_div_assoc, le_div_iff₀ hx]
  linarith only [sq_nonneg (t*y-x)]

-- p.23 | 例2.1.9 整题，乘积为 1 时的循环分式
theorem ex219 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a*b*c=1) :
    1 ≤ 1/(a^2+a+1)+1/(b^2+b+1)+1/(c^2+c+1) := by
  obtain ⟨m,n,p,hm,hn,hp,ea,eb,ec⟩ := param3 ha hb hc h
  let s := m^2+n^2+p^2
  have hs : 0 < s := by dsimp [s]; positivity
  have term (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
      2*s*x^2-(x^4+x^2*y*z+y^2*z^2) ≤ s^2*(1/((y*z/x^2)^2+y*z/x^2+1)) := by
    have he : 1/((y*z/x^2)^2+y*z/x^2+1) = (x^2)^2/(x^4+x^2*y*z+y^2*z^2) := by
      field_simp
      ring
    rw [he]
    exact engelTerm (by positivity) _ _
  rw [ea,eb,ec]
  apply le_of_mul_le_mul_left _ (show 0 < s^2 by positivity)
  have h1 := term m n p hm hn hp
  have h2 := term n p m hn hp hm
  have h3 := term p m n hp hm hn
  dsimp [s] at h1 h2 h3 ⊢
  linarith only [h1,h2,h3,sq_nonneg (m*(n-p)),sq_nonneg (n*(p-m)),sq_nonneg (p*(m-n))]

private lemma pos215 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    1/3 ≤ a^2/(a^2+2*(a+b)^2)+b^2/(b^2+2*(b+c)^2)+c^2/(c^2+2*(c+a)^2) := by
  have h : b/a*(c/b)*(a/c)=1 := by field_simp; ring
  obtain ⟨m,n,p,hm,hn,hp,ea,eb,ec⟩ :=
    param3 (by positivity) (by positivity) (by positivity) h
  let s := 3*(m^2+n^2+p^2)
  have hs : 0 < s := by dsimp [s]; positivity
  have term (u v x y z : ℝ) (hu : 0 < u) (hv : 0 < v)
      (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (he : v/u=y*z/x^2) :
      2*s*x^2-(x^4+2*(x^2+y*z)^2) ≤ s^2*(u^2/(u^2+2*(u+v)^2)) := by
    have h1 : u^2/(u^2+2*(u+v)^2) = 1/(1+2*(1+v/u)^2) := by field_simp
    have h2 : 1/(1+2*(1+y*z/x^2)^2) = (x^2)^2/(x^4+2*(x^2+y*z)^2) := by
      field_simp
      ring
    rw [h1,he,h2]
    exact engelTerm (by positivity) _ _
  apply le_of_mul_le_mul_left _ (show 0 < s^2 by positivity)
  have h1 := term a b m n p ha hb hm hn hp ea
  have h2 := term b c n p m hb hc hn hp hm eb
  have h3 := term c a p m n hc ha hp hm hn ec
  dsimp [s] at h1 h2 h3 ⊢
  linarith only [h1,h2,h3,ex2115_factor m n p,
    sq_nonneg (m*(n-p)),sq_nonneg (n*(p-m)),sq_nonneg (p*(m-n))]

-- p.26 | 例2.1.15 整题，允许一个变量为零
theorem ex2115 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a+b) (hbc : 0 < b+c) (hca : 0 < c+a) :
    1/3 ≤ a^2/(a^2+2*(a+b)^2)+b^2/(b^2+2*(b+c)^2)+c^2/(c^2+2*(c+a)^2) := by
  have term (x : ℝ) (hx : 0 < x) : x^2/(x^2+2*(x+0)^2) = 1/3 := by
    field_simp
    ring
  rcases ha.eq_or_lt with h|h
  · subst a
    rw [term c (by linarith)]
    exact le_add_of_nonneg_left (by positivity)
  rcases hb.eq_or_lt with g|g
  · subst b
    rw [term a h]
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  rcases hc.eq_or_lt with f|f
  · subst c
    rw [term b g]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
  exact pos215 a b c h g f

-- p.29 | 例2.2.2 第三问，书中给出的反例 a=1/10000，b=c=100
theorem ex222_counter :
    let a := (1:ℝ)/10000
    let b := (100:ℝ)
    let c := (100:ℝ)
    0 < a ∧ 0 < b ∧ 0 < c ∧ a*b*c=1 ∧
    a/Real.sqrt (7+b^3+c^3)+b/Real.sqrt (7+c^3+a^3)+c/Real.sqrt (7+a^3+b^3) < 1 := by
  have bound (x d : ℝ) (hx : x ≤ 100) (hd : 1000000 ≤ d) : x/Real.sqrt d < 1/4 := by
    have hr : 1000 ≤ Real.sqrt d := by
      nlinarith only [hd,Real.sq_sqrt (show 0 ≤ d by linarith),Real.sqrt_nonneg d]
    rw [div_lt_iff₀ (by linarith : 0 < Real.sqrt d)]
    linarith
  dsimp only
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  have h1 := bound (1/10000) (7+100^3+100^3) (by norm_num) (by norm_num)
  have h2 := bound 100 (7+100^3+(1/10000)^3) (by norm_num) (by norm_num)
  have h3 := bound 100 (7+(1/10000)^3+100^3) (by norm_num) (by norm_num)
  linarith only [h1,h2,h3]

private lemma am3 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    27*x*y*z ≤ (x+y+z)^3 := by
  linarith only [mul_nonneg hx.le (sq_nonneg (y-z)),
    mul_nonneg hy.le (sq_nonneg (x-z)), mul_nonneg hz.le (sq_nonneg (x-y)),
    mul_nonneg (show 0 ≤ x+y+z by positivity)
      (show 0 ≤ (x-y)^2+(y-z)^2+(z-x)^2 by positivity)]

private lemma am4 (x y z w : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    256*x*y*z*w ≤ (x+y+z+w)^4 := by
  have h1 : 4*x*y ≤ (x+y)^2 := by linarith only [sq_nonneg (x-y)]
  have h2 : 4*z*w ≤ (z+w)^2 := by linarith only [sq_nonneg (z-w)]
  have h3 : 4*(x+y)*(z+w) ≤ (x+y+z+w)^2 := by linarith only [sq_nonneg (x+y-(z+w))]
  linarith only [mul_le_mul h1 h2 (by positivity) (by positivity),
    pow_le_pow_left₀ (by positivity) h3 2]

private lemma col3 {x y z t X Y Z T : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (_ht : 0 < t)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hT : 0 < T)
    (he : t^3=x*y*z) (hlt : X*Y*Z < T^3) :
    3*t < T*(x/X+y/Y+z/Z) := by
  have hh := mul_lt_mul_of_pos_right hlt (show 0 < (x/X)*(y/Y)*(z/Z) by positivity)
  have hdiv : X*Y*Z*((x/X)*(y/Y)*(z/Z)) = x*y*z := by field_simp
  rw [hdiv] at hh
  have ha := am3 (x/X) (y/Y) (z/Z)
    (by positivity) (by positivity) (by positivity)
  have hh' : (3*t)^3 < (T*(x/X+y/Y+z/Z))^3 := by
    rw [mul_pow,mul_pow,he]
    linarith only [hh,mul_le_mul_of_nonneg_left ha (show 0 ≤ T^3 by positivity)]
  by_contra! hn
  exact not_le_of_gt hh' (pow_le_pow_left₀ (by positivity) hn 3)

private lemma col4 {x y z w t X Y Z W T : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (_ht : 0 < t)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hW : 0 < W) (hT : 0 < T)
    (he : t^4=x*y*z*w) (hlt : X*Y*Z*W < T^4) :
    4*t < T*(x/X+y/Y+z/Z+w/W) := by
  have hh := mul_lt_mul_of_pos_right hlt (show 0 < (x/X)*(y/Y)*(z/Z)*(w/W) by positivity)
  have hdiv : X*Y*Z*W*((x/X)*(y/Y)*(z/Z)*(w/W)) = x*y*z*w := by field_simp
  rw [hdiv] at hh
  have ha := am4 (x/X) (y/Y) (z/Z) (w/W)
    (by positivity) (by positivity) (by positivity) (by positivity)
  have hh' : (4*t)^4 < (T*(x/X+y/Y+z/Z+w/W))^4 := by
    rw [mul_pow,mul_pow,he]
    linarith only [hh,mul_le_mul_of_nonneg_left ha (show 0 ≤ T^4 by positivity)]
  by_contra! hn
  exact not_le_of_gt hh' (pow_le_pow_left₀ (by positivity) hn 4)

private lemma hold33 {x1 x2 x3 y1 y2 y3 z1 z2 z3 t1 t2 t3 : ℝ}
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hz1 : 0 < z1) (hz2 : 0 < z2) (hz3 : 0 < z3)
    (ht1 : 0 < t1) (ht2 : 0 < t2) (ht3 : 0 < t3)
    (he1 : t1^3=x1*y1*z1)
    (he2 : t2^3=x2*y2*z2)
    (he3 : t3^3=x3*y3*z3) :
    (t1+t2+t3)^3 ≤ (x1+x2+x3)*(y1+y2+y3)*(z1+z2+z3) := by
  by_contra! hlt
  have hX : 0 < x1+x2+x3 := by positivity
  have hY : 0 < y1+y2+y3 := by positivity
  have hZ : 0 < z1+z2+z3 := by positivity
  have hT : 0 < t1+t2+t3 := by positivity
  have h1 := col3 hx1 hy1 hz1 ht1 hX hY hZ hT he1 hlt
  have h2 := col3 hx2 hy2 hz2 ht2 hX hY hZ hT he2 hlt
  have h3 := col3 hx3 hy3 hz3 ht3 hX hY hZ hT he3 hlt
  have e0 : (t1+t2+t3)*(x1/(x1+x2+x3)+x2/(x1+x2+x3)+x3/(x1+x2+x3)) = t1+t2+t3 := by
    rw [← add_div,← add_div, div_self hX.ne', mul_one]
  have e1 : (t1+t2+t3)*(y1/(y1+y2+y3)+y2/(y1+y2+y3)+y3/(y1+y2+y3)) = t1+t2+t3 := by
    rw [← add_div,← add_div, div_self hY.ne', mul_one]
  have e2 : (t1+t2+t3)*(z1/(z1+z2+z3)+z2/(z1+z2+z3)+z3/(z1+z2+z3)) = t1+t2+t3 := by
    rw [← add_div,← add_div, div_self hZ.ne', mul_one]
  linarith only [h1,h2,h3,e0,e1,e2]

private lemma hold44 {x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4 w1 w2 w3 w4 t1 t2 t3 t4 : ℝ}
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3) (hx4 : 0 < x4)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hz1 : 0 < z1) (hz2 : 0 < z2) (hz3 : 0 < z3) (hz4 : 0 < z4)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) (hw4 : 0 < w4)
    (ht1 : 0 < t1) (ht2 : 0 < t2) (ht3 : 0 < t3) (ht4 : 0 < t4)
    (he1 : t1^4=x1*y1*z1*w1)
    (he2 : t2^4=x2*y2*z2*w2)
    (he3 : t3^4=x3*y3*z3*w3)
    (he4 : t4^4=x4*y4*z4*w4) :
    (t1+t2+t3+t4)^4 ≤ (x1+x2+x3+x4)*(y1+y2+y3+y4)*(z1+z2+z3+z4)*(w1+w2+w3+w4) := by
  by_contra! hlt
  have hX : 0 < x1+x2+x3+x4 := by positivity
  have hY : 0 < y1+y2+y3+y4 := by positivity
  have hZ : 0 < z1+z2+z3+z4 := by positivity
  have hW : 0 < w1+w2+w3+w4 := by positivity
  have hT : 0 < t1+t2+t3+t4 := by positivity
  have h1 := col4 hx1 hy1 hz1 hw1 ht1 hX hY hZ hW hT he1 hlt
  have h2 := col4 hx2 hy2 hz2 hw2 ht2 hX hY hZ hW hT he2 hlt
  have h3 := col4 hx3 hy3 hz3 hw3 ht3 hX hY hZ hW hT he3 hlt
  have h4 := col4 hx4 hy4 hz4 hw4 ht4 hX hY hZ hW hT he4 hlt
  have e0 : (t1+t2+t3+t4)*(x1/(x1+x2+x3+x4)+x2/(x1+x2+x3+x4)+x3/(x1+x2+x3+x4)+x4/(x1+x2+x3+x4)) = t1+t2+t3+t4 := by
    rw [← add_div,← add_div,← add_div, div_self hX.ne', mul_one]
  have e1 : (t1+t2+t3+t4)*(y1/(y1+y2+y3+y4)+y2/(y1+y2+y3+y4)+y3/(y1+y2+y3+y4)+y4/(y1+y2+y3+y4)) = t1+t2+t3+t4 := by
    rw [← add_div,← add_div,← add_div, div_self hY.ne', mul_one]
  have e2 : (t1+t2+t3+t4)*(z1/(z1+z2+z3+z4)+z2/(z1+z2+z3+z4)+z3/(z1+z2+z3+z4)+z4/(z1+z2+z3+z4)) = t1+t2+t3+t4 := by
    rw [← add_div,← add_div,← add_div, div_self hZ.ne', mul_one]
  have e3 : (t1+t2+t3+t4)*(w1/(w1+w2+w3+w4)+w2/(w1+w2+w3+w4)+w3/(w1+w2+w3+w4)+w4/(w1+w2+w3+w4)) = t1+t2+t3+t4 := by
    rw [← add_div,← add_div,← add_div, div_self hW.ne', mul_one]
  linarith only [h1,h2,h3,h4,e0,e1,e2,e3]

private lemma hold42 {x1 x2 y1 y2 z1 z2 w1 w2 t1 t2 : ℝ}
    (hx1 : 0 < x1) (hx2 : 0 < x2)
    (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hz1 : 0 < z1) (hz2 : 0 < z2)
    (hw1 : 0 < w1) (hw2 : 0 < w2)
    (ht1 : 0 < t1) (ht2 : 0 < t2)
    (he1 : t1^4=x1*y1*z1*w1)
    (he2 : t2^4=x2*y2*z2*w2) :
    (t1+t2)^4 ≤ (x1+x2)*(y1+y2)*(z1+z2)*(w1+w2) := by
  by_contra! hlt
  have hX : 0 < x1+x2 := by positivity
  have hY : 0 < y1+y2 := by positivity
  have hZ : 0 < z1+z2 := by positivity
  have hW : 0 < w1+w2 := by positivity
  have hT : 0 < t1+t2 := by positivity
  have h1 := col4 hx1 hy1 hz1 hw1 ht1 hX hY hZ hW hT he1 hlt
  have h2 := col4 hx2 hy2 hz2 hw2 ht2 hX hY hZ hW hT he2 hlt
  have e0 : (t1+t2)*(x1/(x1+x2)+x2/(x1+x2)) = t1+t2 := by
    rw [← add_div, div_self hX.ne', mul_one]
  have e1 : (t1+t2)*(y1/(y1+y2)+y2/(y1+y2)) = t1+t2 := by
    rw [← add_div, div_self hY.ne', mul_one]
  have e2 : (t1+t2)*(z1/(z1+z2)+z2/(z1+z2)) = t1+t2 := by
    rw [← add_div, div_self hZ.ne', mul_one]
  have e3 : (t1+t2)*(w1/(w1+w2)+w2/(w1+w2)) = t1+t2 := by
    rw [← add_div, div_self hW.ne', mul_one]
  linarith only [h1,h2,e0,e1,e2,e3]

private lemma hold43 {x1 x2 x3 y1 y2 y3 z1 z2 z3 w1 w2 w3 t1 t2 t3 : ℝ}
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hz1 : 0 < z1) (hz2 : 0 < z2) (hz3 : 0 < z3)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (ht1 : 0 < t1) (ht2 : 0 < t2) (ht3 : 0 < t3)
    (he1 : t1^4=x1*y1*z1*w1)
    (he2 : t2^4=x2*y2*z2*w2)
    (he3 : t3^4=x3*y3*z3*w3) :
    (t1+t2+t3)^4 ≤ (x1+x2+x3)*(y1+y2+y3)*(z1+z2+z3)*(w1+w2+w3) := by
  by_contra! hlt
  have hX : 0 < x1+x2+x3 := by positivity
  have hY : 0 < y1+y2+y3 := by positivity
  have hZ : 0 < z1+z2+z3 := by positivity
  have hW : 0 < w1+w2+w3 := by positivity
  have hT : 0 < t1+t2+t3 := by positivity
  have h1 := col4 hx1 hy1 hz1 hw1 ht1 hX hY hZ hW hT he1 hlt
  have h2 := col4 hx2 hy2 hz2 hw2 ht2 hX hY hZ hW hT he2 hlt
  have h3 := col4 hx3 hy3 hz3 hw3 ht3 hX hY hZ hW hT he3 hlt
  have e0 : (t1+t2+t3)*(x1/(x1+x2+x3)+x2/(x1+x2+x3)+x3/(x1+x2+x3)) = t1+t2+t3 := by
    rw [← add_div,← add_div, div_self hX.ne', mul_one]
  have e1 : (t1+t2+t3)*(y1/(y1+y2+y3)+y2/(y1+y2+y3)+y3/(y1+y2+y3)) = t1+t2+t3 := by
    rw [← add_div,← add_div, div_self hY.ne', mul_one]
  have e2 : (t1+t2+t3)*(z1/(z1+z2+z3)+z2/(z1+z2+z3)+z3/(z1+z2+z3)) = t1+t2+t3 := by
    rw [← add_div,← add_div, div_self hZ.ne', mul_one]
  have e3 : (t1+t2+t3)*(w1/(w1+w2+w3)+w2/(w1+w2+w3)+w3/(w1+w2+w3)) = t1+t2+t3 := by
    rw [← add_div,← add_div, div_self hW.ne', mul_one]
  linarith only [h1,h2,h3,e0,e1,e2,e3]

-- p.30 | 例2.2.4 整题，立方项分入三列
theorem ex224 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a+b+c)^3 ≤ (a^5-a^2+3)*(b^5-b^2+3)*(c^5-c^2+3) := by
  have step (x : ℝ) (hx : 0 < x) : x^3+2 ≤ x^5-x^2+3 := by
    linarith only [mul_nonneg (sq_nonneg (x-1))
      (show 0 ≤ (x+1)*(x^2+x+1) by positivity)]
  have h := hold33
    (x1 := a^3) (x2 := 1) (x3 := 1)
    (y1 := 1) (y2 := b^3) (y3 := 1)
    (z1 := 1) (z2 := 1) (z3 := c^3)
    (t1 := a) (t2 := b) (t3 := c)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by ring) (by ring) (by ring)
  have h' : (a+b+c)^3 ≤ (a^3+2)*(b^3+2)*(c^3+2) := by linarith only [h]
  have vb := step b hb
  have vc := step c hc
  exact h'.trans (mul_le_mul (mul_le_mul (step a ha) vb (by positivity)
    (by linarith [show 0 < a^3 by positivity, step a ha])) vc (by positivity)
    (mul_nonneg (by linarith [show 0 < a^3 by positivity, step a ha])
      (by linarith [show 0 < b^3 by positivity])))

-- p.30 | 例2.2.5 整题，四行 Hölder
theorem ex225 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a*b+b*c+c*a=3) : 8 ≤ (1+a^2)*(1+b^2)*(1+c^2) := by
  have hh := hold44
    (x1 := a^2*b^2) (x2 := a^2) (x3 := b^2) (x4 := 1)
    (y1 := b^2) (y2 := c^2) (y3 := b^2*c^2) (y4 := 1)
    (z1 := a^2) (z2 := a^2*c^2) (z3 := c^2) (z4 := 1)
    (w1 := 1) (w2 := 1) (w3 := 1) (w4 := 1)
    (t1 := a*b) (t2 := c*a) (t3 := b*c) (t4 := 1)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by ring) (by ring) (by ring) (by ring)
  rw [show a*b+c*a+b*c+1=4 by linarith] at hh
  have he : 8^2 ≤ ((1+a^2)*(1+b^2)*(1+c^2))^2 := by linarith only [hh]
  exact le_of_sq_le_sq he (by positivity)

noncomputable def rootThree (x : ℝ) : ℝ := x^((↑(3:ℕ) : ℝ)⁻¹)

private lemma rootThree_pos {x : ℝ} (hx : 0 < x) : 0 < rootThree x := by
  unfold rootThree
  positivity

private lemma rootThree_cube {x : ℝ} (hx : 0 < x) : (rootThree x)^3 = x :=
  Real.rpow_inv_natCast_pow hx.le (by norm_num)

-- p.30 | 例2.2.6 整题，三个立方根分母
theorem ex226 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : a+b+c=1) :
    1 ≤ a/rootThree (a+2*b)+b/rootThree (b+2*c)+c/rootThree (c+2*a) := by
  have hterm (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      x^4 = (x/rootThree (x+2*y))*(x/rootThree (x+2*y))*(x/rootThree (x+2*y))*(x*(x+2*y)) := by
    have h1 := rootThree_pos (show 0 < x+2*y by positivity)
    have h2 := rootThree_cube (show 0 < x+2*y by positivity)
    field_simp
    linarith only [congrArg (fun z => x^4*z) h2, h2]
  have hu := rootThree_pos (show 0 < a+2*b by positivity)
  have hv := rootThree_pos (show 0 < b+2*c by positivity)
  have hw := rootThree_pos (show 0 < c+2*a by positivity)
  have hh := hold43
    (x1 := a/rootThree (a+2*b)) (x2 := b/rootThree (b+2*c)) (x3 := c/rootThree (c+2*a))
    (y1 := a/rootThree (a+2*b)) (y2 := b/rootThree (b+2*c)) (y3 := c/rootThree (c+2*a))
    (z1 := a/rootThree (a+2*b)) (z2 := b/rootThree (b+2*c)) (z3 := c/rootThree (c+2*a))
    (w1 := a*(a+2*b)) (w2 := b*(b+2*c)) (w3 := c*(c+2*a))
    (t1 := a) (t2 := b) (t3 := c)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (hterm a b ha hb) (hterm b c hb hc) (hterm c a hc ha)
  have hg : a*(a+2*b)+b*(b+2*c)+c*(c+2*a) = 1 := by
    linarith only [congrArg (fun z : ℝ => z^2) hs]
  rw [hs,hg,one_pow,mul_one] at hh
  by_contra! hlt
  have hl := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : (3:ℕ) ≠ 0)
  linarith only [hh,hl]

-- p.31 | 例2.2.7 整题，三个相等的和
theorem ex227 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a*b+b*c+c*a)*rootThree ((a+b)*(b+c)*(c+a)) ≤
      a^2*(b+c)+b^2*(c+a)+c^2*(a+b) := by
  let r := rootThree ((a+b)*(b+c)*(c+a))
  have hr : 0 < r := rootThree_pos (by positivity)
  have he : r^3 = (a+b)*(b+c)*(c+a) := rootThree_cube (by positivity)
  have hh := hold33
    (x1 := a^2*(b+c)) (x2 := b^2*(c+a)) (x3 := c^2*(a+b))
    (y1 := b^2*(c+a)) (y2 := c^2*(a+b)) (y3 := a^2*(b+c))
    (z1 := a*b*(a+b)) (z2 := b*c*(b+c)) (z3 := c*a*(c+a))
    (t1 := a*b*r) (t2 := b*c*r) (t3 := c*a*r)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by rw [mul_pow,he]; ring) (by rw [mul_pow,he]; ring) (by rw [mul_pow,he]; ring)
  have he' : ((a*b+b*c+c*a)*r)^3 ≤ (a^2*(b+c)+b^2*(c+a)+c^2*(a+b))^3 := by
    linarith only [hh]
  by_contra! hlt
  exact not_lt_of_ge he' (pow_lt_pow_left₀ hlt (by positivity) (by norm_num))

private lemma ex228_one {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a*b*c*d=1) :
    (a+1/a)^4 ≤ (a^4+1)*(b^4+1)*(c^4+1)*(d^4+1) := by
  have hh := hold42
    (x1 := a^4) (x2 := 1)
    (y1 := 1) (y2 := b^4)
    (z1 := 1) (z2 := c^4)
    (w1 := 1) (w2 := d^4)
    (t1 := a) (t2 := b*c*d)
    (by positivity) (by positivity)
    (by positivity) (by positivity)
    (by positivity) (by positivity)
    (by positivity) (by positivity)
    (by positivity) (by positivity)
    (by ring) (by ring)
  rw [show 1/a=b*c*d by rw [div_eq_iff ha.ne']; linarith only [h]]
  linarith only [hh]

-- p.31 | 例2.2.8 整题，含倒数的四次不等式
theorem ex228 (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a*b*c*d=1) :
    (a+b+c+d+1/a+1/b+1/c+1/d)^4 ≤ 4^4*(a^4+1)*(b^4+1)*(c^4+1)*(d^4+1) := by
  let s := a+b+c+d+1/a+1/b+1/c+1/d
  let P := (a^4+1)*(b^4+1)*(c^4+1)*(d^4+1)
  have hs : 0 < s := by dsimp [s]; positivity
  by_contra! hlt
  have haux (x : ℝ) (_hx : 0 < x) (he : x^4 ≤ P) : 4*x < s := by
    by_contra! hh
    have he' := pow_le_pow_left₀ hs.le hh 4
    dsimp [s] at he'
    dsimp [P] at he
    linarith only [he',he,hlt]
  have h1 := haux _ (by positivity) (ex228_one ha hb hc hd h)
  have h2 := haux (b+1/b) (by positivity) (by
    dsimp [P]; linarith only [ex228_one hb hc hd ha (by linarith only [h])])
  have h3 := haux (c+1/c) (by positivity) (by
    dsimp [P]; linarith only [ex228_one hc hd ha hb (by linarith only [h])])
  have h4 := haux (d+1/d) (by positivity) (by
    dsimp [P]; linarith only [ex228_one hd ha hb hc (by linarith only [h])])
  dsimp [s] at h1 h2 h3 h4
  linarith only [h1,h2,h3,h4]

-- p.31 | 例2.2.9 整题，重新排列三行
theorem ex229 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a*b+b*c+c*a)^3 ≤ (a^2+a*b+b^2)*(b^2+b*c+c^2)*(c^2+c*a+a^2) := by
  have hh := hold33
    (x1 := a*b) (x2 := a^2) (x3 := b^2)
    (y1 := a^2) (y2 := c*a) (y3 := c^2)
    (z1 := b^2) (z2 := c^2) (z3 := b*c)
    (t1 := a*b) (t2 := c*a) (t3 := b*c)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by ring) (by ring) (by ring)
  linarith only [hh]

private lemma equalityPair (x y z t : ℝ) (ht : 0 < t)
    (hn : x^2+y^2+z^2=9*t^2) (hxy : 2*x*y ≤ 6*t^2)
    (hh : 2*t^2*(x+y+z)-x*y*z = 10*t^3) :
    (x = -t ∧ y = 2*t ∧ z = 2*t) ∨ (x = 2*t ∧ y = -t ∧ z = 2*t) := by
  have he := congrArg (fun d : ℝ => d * ((2*t^2)^2+(2*t^2-x*y)^2)) hn
  have he' := congrArg (fun d : ℝ => d^2) hh
  dsimp only at he he'
  have hfac : (x*y+2*t^2)^2 * (7*t^2-2*x*y) ≤ 0 := by
    linarith only [he, he', sq_nonneg ((x+y)*(2*t^2-x*y)-2*t^2*z)]
  have hx : x*y+2*t^2=0 := by
    by_contra hn'
    have hp : 0 < 7*t^2-2*x*y := by linarith only [hxy,show 0 < t^2 by positivity]
    exact not_lt_of_ge hfac (mul_pos (sq_pos_of_ne_zero hn') hp)
  have es : x+y+2*z=5*t := by
    apply mul_left_cancel₀ (show t^2 ≠ 0 by positivity)
    linarith only [hh,congrArg (fun d : ℝ => d*z) hx]
  have ez : z=2*t := by
    have es' : x+y = 5*t-2*z := by linarith only [es]
    have hq : (x+y)^2+z^2=5*t^2 := by linarith only [hn,hx]
    rw [es'] at hq
    nlinarith only [hq]
  have hp : (x+t)*(x-2*t)=0 := by
    have hy : x+y=t := by linarith only [ez,es]
    linarith only [congrArg (fun d : ℝ => d*x) hy,hx]
  rcases mul_eq_zero.mp hp with h|h
  · exact Or.inl ⟨by linarith,by linarith,ez⟩
  · exact Or.inr ⟨by linarith,by linarith,ez⟩

-- p.25 | 例2.1.13（2）完整等号条件，参数必须非负
theorem ex2113_eq_real (x y z : ℝ) :
    6*(x+y+z)*(x^2+y^2+z^2) = 27*x*y*z+10*(x^2+y^2+z^2)*Real.sqrt (x^2+y^2+z^2) ↔
    ∃ t : ℝ, 0 ≤ t ∧ ((x = -t ∧ y = 2*t ∧ z = 2*t) ∨
      (x = 2*t ∧ y = -t ∧ z = 2*t) ∨ (x = 2*t ∧ y = 2*t ∧ z = -t)) := by
  constructor
  · intro he
    let t := Real.sqrt (x^2+y^2+z^2)/3
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hn : x^2+y^2+z^2 = 9*t^2 := by
      dsimp [t]
      linarith only [Real.sq_sqrt (by positivity : 0 ≤ x^2+y^2+z^2)]
    have e : Real.sqrt (x^2+y^2+z^2) = 3*t := by dsimp [t]; ring
    rw [e,hn] at he
    refine ⟨t,ht,?_⟩
    rcases ht.eq_or_lt with hz|hp
    · left
      refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
    by_cases hxy : 2*x*y ≤ 6*t^2
    · rcases equalityPair x y z t hp hn hxy (by linarith only [he]) with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    by_cases hyz : 2*y*z ≤ 6*t^2
    · rcases equalityPair y z x t hp (by linarith only [hn]) hyz (by linarith only [he]) with
        ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
      · exact Or.inr (Or.inl ⟨h3,h1,h2⟩)
      · exact Or.inr (Or.inr ⟨h3,h1,h2⟩)
    have hzx : 2*z*x ≤ 6*t^2 := by
      linarith only [hn,hxy,hyz,sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
    rcases equalityPair z x y t hp (by linarith only [hn]) hzx (by linarith only [he]) with
      ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩
    · exact Or.inr (Or.inr ⟨h2,h3,h1⟩)
    · exact Or.inl ⟨h2,h3,h1⟩
  · rintro ⟨t,ht,he⟩
    have hn : x^2+y^2+z^2 = (3*t)^2 := by
      rcases he with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> ring
    rw [hn, Real.sqrt_sq (by positivity)]
    rcases he with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> ring

-- p.24 | 例2.1.13（1）完整等号条件，没有额外的循环排列
theorem ex2113_eq_first (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    6*(x+y-z)*(x^2+y^2+z^2)+27*x*y*z =
    10*(x^2+y^2+z^2)*Real.sqrt (x^2+y^2+z^2) ↔ x=y ∧ y=2*z := by
  have h := ex2113_eq_real x y (-z)
  rw [neg_sq] at h
  constructor
  · intro he
    obtain ⟨t,ht,hh⟩ := h.mp (by linarith only [he])
    rcases hh with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩|⟨h1,h2,h3⟩ <;> constructor <;> linarith
  · rintro ⟨he,hf⟩
    have hh := h.mpr ⟨z,hz,Or.inr (Or.inr ⟨he.trans hf,hf,rfl⟩)⟩
    linarith only [hh]

-- p.27 | 第2.2节推论1 整条，第三行统一用 t,u,v
theorem holder_three (a b c x y z t u v : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) :
    (a*x*t+b*y*u+c*z*v)^3 ≤ (a^3+b^3+c^3)*(x^3+y^3+z^3)*(t^3+u^3+v^3) := by
  exact hold33
    (x1 := a^3) (x2 := b^3) (x3 := c^3)
    (y1 := x^3) (y2 := y^3) (y3 := z^3)
    (z1 := t^3) (z2 := u^3) (z3 := v^3)
    (t1 := a*x*t) (t2 := b*y*u) (t3 := c*z*v)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (by ring) (by ring) (by ring)

end BookC

-- 对每项公开声明检查全部传递公理依赖。

#print axioms BookC.ex2110
#print axioms BookC.ex2111_cauchy
#print axioms BookC.ex2111_upper
#print axioms BookC.ex2111
#print axioms BookC.ex2112_fraction
#print axioms BookC.ex2112
#print axioms BookC.ex2113_linear
#print axioms BookC.ex2113_factor
#print axioms BookC.ex2113_real
#print axioms BookC.ex2113_first
#print axioms BookC.ex2113_negative_k
#print axioms BookC.ex2115_factor
#print axioms BookC.ex2116_factor
#print axioms BookC.ex221
#print axioms BookC.ex221_amgm
#print axioms BookC.ex221_counter
#print axioms BookC.ex222_first
#print axioms BookC.ex222_second
#print axioms BookC.ex223
#print axioms BookC.ex2210_boundary
#print axioms BookC.ex2210_factor
#print axioms BookC.ex2210_schur
#print axioms BookC.ex2210
#print axioms BookC.ex219
#print axioms BookC.ex2115
#print axioms BookC.ex222_counter
#print axioms BookC.ex224
#print axioms BookC.ex225
#print axioms BookC.ex226
#print axioms BookC.ex227
#print axioms BookC.ex228
#print axioms BookC.ex229
#print axioms BookC.ex2113_eq_real
#print axioms BookC.ex2113_eq_first
#print axioms BookC.holder_three
