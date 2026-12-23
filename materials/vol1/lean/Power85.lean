import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
namespace Power85
open Real
private theorem facts (q : ℝ) (h : (3/2:ℝ)^(2*q)=3) : 4/3 ≤ q ∧ q ≤ 34/25 := by
  constructor
  · by_contra! e
    have l := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3/2) (show 2*q*↑(3:ℕ) ≤ ↑(8:ℕ) by norm_num; linarith)
    rw [rpow_mul_natCast (by norm_num),h,rpow_natCast] at l
    norm_num at l
  · by_contra! e
    have l := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3/2) (show ↑(68:ℕ) ≤ 2*q*↑(25:ℕ) by norm_num; linarith)
    rw [rpow_mul_natCast (by norm_num),h,rpow_natCast] at l
    norm_num at l

private theorem tangent (x q : ℝ) (hx : 0 < x) (hq : 1 ≤ q) :
    1+q*(x-1) ≤ x^q := by
  have hp : 0 < q := by linarith
  have m := geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ q⁻¹)
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hq)) (rpow_pos_of_pos hx q).le zero_le_one (by ring)
  rw [rpow_rpow_inv hx.le hp.ne',one_rpow] at m
  field_simp at m
  rw [le_div_iff₀ hp] at m
  linarith

private theorem upper (x r : ℝ) (hx : 0 < x) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    x^r ≤ 1+r*(x-1) := by
  have m := geom_mean_le_arith_mean2_weighted hr (sub_nonneg.mpr hr') hx.le zero_le_one (by ring)
  rw [one_rpow] at m
  linarith

private theorem single (q t : ℝ) (hq : (3/2:ℝ)^(2*q)=3) (ht : 0<t) (ht' : t ≤ 1) :
    1+2*t^q ≤ 3*((2+t)/3)^(2*q) := by
  obtain ⟨l,r⟩ := facts q hq
  let u := t^((3:ℝ)⁻¹)
  have hu : 0 < u := by unfold u; positivity
  have hu3 : u^3=t := rpow_inv_natCast_pow ht.le (by norm_num)
  have hu1 : u ≤ 1 := by unfold u; exact rpow_le_one ht.le ht' (by norm_num)
  rw [show t^q=t*t^(q-1) by rw [mul_comm,← rpow_add_one ht.ne',sub_add_cancel]]
  rcases le_total u (2/3) with h | h
  · have hu' : t^(q-1) ≤ u := rpow_le_rpow_of_exponent_ge ht ht' (by linarith : (3:ℝ)⁻¹ ≤ q-1)
    rw [show 3*((2+t)/3)^(2*q)=(3/2*((2+t)/3))^(2*q) by rw [mul_rpow (by norm_num) (by positivity),hq]]
    refine le_trans ?_ (tangent _ _ (by positivity) (by linarith))
    nlinarith [mul_le_mul_of_nonneg_left (show 2*t^(q-1) ≤ q by linarith) ht.le]
  have bound : t^(q-1) ≤ 1+(q-1)*(t-1) - (8/25)*(u+2)*(u-1)^2 := by
    let a := (3*q-4)/2
    have m := geom_mean_le_arith_mean2_weighted (show 0 ≤ a by unfold a; linarith)
      (show 0 ≤ 1-a by unfold a; linarith) ht.le hu.le (by ring)
    unfold u at m
    rw [← rpow_mul ht.le,← rpow_add ht,show a+3⁻¹*(1-a)=q-1 by unfold a; ring] at m
    refine m.trans ?_
    change a*t+(1-a)*u ≤ _
    rw [← hu3]
    unfold a
    linear_combination (u+2)*(u-1)^2/2 * r
  have s : (u^2+u+1)^2 ≤ (19/6*u)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  have g : (11/100)*(t-1)^2 ≤ 2*t*(8/25)*(u+2)*(u-1)^2 := by
    rw [← hu3,show u^3-1=(u^2+u+1)*(u-1) by ring,mul_pow]
    have f : (11/100)*(u^2+u+1)^2 ≤ 2*u^3*(8/25)*(u+2) := by
      have j : 11/100*(19/6:ℝ)^2 ≤ 2*u*(8/25)*(u+2) := by nlinarith
      nlinarith only [s,mul_le_mul_of_nonneg_right j (sq_nonneg u)]
    exact (mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right f (sq_nonneg _))
  have sq : (1+q*((2+t)/3-1))^2 ≤ ((2+t)/3)^(2*q) := by
    rw [mul_comm (2:ℝ),← Nat.cast_ofNat (R:=ℝ) (n:=2),rpow_mul_natCast (by positivity)]
    apply pow_le_pow_left₀ _ (tangent _ _ (by positivity) (by linarith))
    nlinarith
  have j : 2*(q-1)-q^2/3 ≤ 11/100 := by nlinarith [sq_nonneg (q-34/25)]
  nlinarith only [sq,g,mul_le_mul_of_nonneg_left bound ht.le,mul_le_mul_of_nonneg_right j (sq_nonneg (t-1))]



private theorem normed (q x y t : ℝ) (hq : (3/2:ℝ)^(2*q)=3) (hx : 0<x) (hy : 0<y)
    (ht : 0<t) (ht1 : t ≤ 1) (e : x+y=2) :
    (x*y)^q+(y*t)^q+(t*x)^q ≤ 3*((x+y+t)/3)^(2*q) := by
  obtain ⟨l,r⟩ := facts q hq
  have b (a : ℝ) (ha : 0<a) : a^q ≤ a*(1+(q-1)*(a-1)) := by
    have m := mul_le_mul_of_nonneg_left (upper a (q-1) ha (by linarith) (by linarith)) ha.le
    rw [mul_comm a (a^(q-1)),← rpow_add_one ha.ne',sub_add_cancel] at m
    exact m
  have xy : x*y ≤ 1 := by nlinarith [sq_nonneg (x-y),congrArg (fun a : ℝ => a^2) e]
  have m := rpow_le_rpow_of_exponent_ge (by positivity : 0<x*y) xy (show 1 ≤ q by linarith)
  rw [rpow_one] at m
  have k : x^q+y^q ≤ 2+(1-x*y) := by
    have j := b y hy
    have i := b x hx
    rw [show y=2-x by linarith] at j ⊢
    nlinarith only [i,j,mul_nonneg (show 0 ≤ 3-2*q by linarith) (sq_nonneg (x-1))]
  rw [e,mul_rpow hy.le ht.le,mul_rpow ht.le hx.le]
  refine le_trans ?_ (single q t hq ht ht1)
  nlinarith only [m,mul_le_mul_of_nonneg_left k (rpow_pos_of_pos ht q).le,
    mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr (rpow_le_one ht.le ht1 (show 0 ≤ q by linarith)))]

private theorem ordered (q x y z : ℝ) (hq : (3/2:ℝ)^(2*q)=3) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hzx : z ≤ x) (hzy : z ≤ y) :
    (x*y)^q+(y*z)^q+(z*x)^q ≤ 3*((x+y+z)/3)^(2*q) := by
  let a := (x+y)/2
  have ha : 0<a := by unfold a; positivity
  have h := normed q (x/a) (y/a) (z/a) hq (by positivity) (by positivity) (by positivity)
    ((div_le_one ha).mpr (by unfold a; linarith)) (by rw [← add_div,div_eq_iff ha.ne']; unfold a; ring)
  rw [show x/a*(y/a)=x*y/(a*a) by exact div_mul_div_comm ..,show y/a*(z/a)=y*z/(a*a) by exact div_mul_div_comm ..,show z/a*(x/a)=z*x/(a*a) by exact div_mul_div_comm ..,← add_div,← add_div,
    show (x+y+z)/a/3=((x+y+z)/3)/a by ring,
    div_rpow (by positivity) (by positivity),div_rpow (by positivity) (by positivity),
    div_rpow (by positivity) (by positivity),div_rpow (by positivity) ha.le,
    ← add_div,← add_div,← mul_div_assoc (3:ℝ),show a*a=a^(2:ℝ) by norm_num; ring,
    ← rpow_mul ha.le] at h
  exact (div_le_div_iff_of_pos_right (by positivity : 0<a^(2*q))).mp h

theorem sharp (q x y z : ℝ) (hq : (3/2:ℝ)^(2*q)=3) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    (x*y)^q+(y*z)^q+(z*x)^q ≤ 3*((x+y+z)/3)^(2*q) := by
  rcases le_total z x with h | h
  · rcases le_total z y with j | j
    · exact ordered q x y z hq hx hy hz h j
    · convert ordered q z x y hq hz hx hy j (j.trans h) using 1 <;> ring_nf
  · rcases le_total x y with j | j
    · convert ordered q y z x hq hy hz hx j h using 1 <;> ring_nf
    · convert ordered q z x y hq hz hx hy (j.trans h) j using 1 <;> ring_nf



noncomputable def K : ℝ := log 3 / (log 3 - log 2)
theorem eqK : (3/2:ℝ)^K=3 := by
  unfold K
  rw [← log_div (by norm_num) (by norm_num),rpow_def_of_pos (by norm_num),
    mul_div_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<3/2)).ne',exp_log (by norm_num)]

theorem posK : 0 < K := by
  have h := (facts (K/2) (by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),eqK])).1
  linarith

theorem positive (k a b c : ℝ) (hk : 0<k) (hl : k ≤ K) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    3*((a^k+b^k+c^k)/3)^k⁻¹ ≤ a*b/c+b*c/a+c*a/b := by
  let m := (a*b/c+b*c/a+c*a/b)/3
  have hm : 0<m := by unfold m; positivity
  have h := sharp (K/2) (a*b/c) (b*c/a) (c*a/b) (by rw [show 2*(K/2)=K by ring,eqK])
    (by positivity) (by positivity) (by positivity)
  have g (x : ℝ) (hx : 0<x) : (x*x)^(K/2)=x^K := by
    rw [show x*x=x^(2:ℝ) by norm_num; ring,← rpow_mul hx.le,show 2*(K/2)=K by ring]
  rw [show a*b/c*(b*c/a)=b*b by field_simp; ring,show b*c/a*(c*a/b)=c*c by field_simp; ring,
    show c*a/b*(a*b/c)=a*a by field_simp; ring,g _ hb,g _ hc,g _ ha,show 2*(K/2)=K by ring] at h
  change b^K+c^K+a^K ≤ 3*m^K at h
  have hp := posK
  have aux (x : ℝ) (hx : 0<x) : (x/m)^k ≤ 1+k/K*((x/m)^K-1) := by
    have j := upper ((x/m)^K) (k/K) (by positivity) (by positivity) ((div_le_one hp).mpr hl)
    rw [← rpow_mul (by positivity),mul_div_cancel₀ _ hp.ne'] at j
    exact j
  have s : (a/m)^K+(b/m)^K+(c/m)^K ≤ 3 := by
    rw [div_rpow ha.le hm.le,div_rpow hb.le hm.le,div_rpow hc.le hm.le,← add_div,← add_div,
      div_le_iff₀ (by positivity)]
    linarith
  have j : (a/m)^k+(b/m)^k+(c/m)^k ≤ 3 := by
    linarith only [aux a ha,aux b hb,aux c hc,mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ k/K)]
  rw [div_rpow ha.le hm.le,div_rpow hb.le hm.le,div_rpow hc.le hm.le,← add_div,← add_div,
    div_le_iff₀ (by positivity)] at j
  have d := (rpow_inv_le_iff_of_pos (by positivity : 0 ≤ (a^k+b^k+c^k)/3) hm.le hk).mpr (by linarith)
  unfold m at d
  linarith

private theorem gm (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (a*b*c)^(1/3:ℝ) ≤ (a+b+c)/3 := by
  have w : (0:ℝ) ≤ 1/3 := by norm_num
  rw [mul_rpow (by positivity) hc.le,mul_rpow ha.le hb.le]
  linarith only [geom_mean_le_arith_mean3_weighted w w w ha.le hb.le hc.le (by norm_num)]

theorem zero (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    3*(a*b*c)^(1/3:ℝ) ≤ a*b/c+b*c/a+c*a/b := by
  have h := gm (a*b/c) (b*c/a) (c*a/b) (by positivity) (by positivity) (by positivity)
  rw [show a*b/c*(b*c/a)*(c*a/b)=a*b*c by field_simp; ring] at h
  linarith

theorem negative (k a b c : ℝ) (hk : k<0) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    3*((a^k+b^k+c^k)/3)^k⁻¹ ≤ a*b/c+b*c/a+c*a/b := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 3)) (zero a b c ha hb hc)
  rw [rpow_inv_le_iff_of_neg (by positivity) (by positivity) hk,← rpow_mul (by positivity),
    mul_comm (1/3:ℝ),rpow_mul (by positivity),mul_rpow (by positivity) hc.le,mul_rpow ha.le hb.le]
  exact gm _ _ _ (by positivity) (by positivity) (by positivity)


theorem necessary (k : ℝ) (hk : 0<k)
    (h : ∀ a b c : ℝ, 0<a → 0<b → 0<c →
      3*((a^k+b^k+c^k)/3)^k⁻¹ ≤ a*b/c+b*c/a+c*a/b) : k ≤ K := by
  rw [← rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<3/2),eqK]
  by_contra! e
  let m := ((1:ℝ)/3)^k⁻¹
  have hm : 2/3 < m := by
    apply (rpow_lt_rpow_iff (by norm_num) (by unfold m; positivity) hk).mp
    unfold m
    rw [rpow_inv_rpow (by norm_num) hk.ne',show (2:ℝ)/3=(3/2:ℝ)⁻¹ by norm_num,
      inv_rpow (by norm_num),one_div]
    exact (inv_lt_inv₀ (by positivity) (by norm_num)).mpr e
  let x := Real.sqrt ((3*m-2)/2)
  have p : 0 < (3*m-2)/2 := by linarith
  have hx : 0<x := Real.sqrt_pos.2 p
  have j := h x x 1 hx hx one_pos
  rw [div_one,mul_one,one_mul,div_self hx.ne',one_rpow] at j
  have b : m ≤ ((x^k+x^k+1)/3)^k⁻¹ := by
    apply rpow_le_rpow (by norm_num) _ (by positivity)
    linarith [rpow_pos_of_pos hx k]
  have sq : x^2=(3*m-2)/2 := Real.sq_sqrt p.le
  nlinarith

theorem q85_3 (k : ℝ) : (∀ a b c : ℝ, 0<a → 0<b → 0<c →
    3*(if k=0 then (a*b*c)^(1/3:ℝ) else ((a^k+b^k+c^k)/3)^k⁻¹) ≤
      a*b/c+b*c/a+c*a/b) ↔ k ≤ K := by
  rcases lt_trichotomy k 0 with h | h | h
  · simp only [if_neg h.ne]
    exact iff_of_true (fun a b c => negative k a b c h) (h.trans posK).le
  · subst k
    simp only [if_pos rfl]
    exact iff_of_true zero posK.le
  · simp only [if_neg h.ne']
    exact ⟨necessary k h, fun l a b c => positive k a b c h l⟩
end Power85

namespace Power85
open Real
theorem p164_note : IsGreatest {k : ℝ | ∀ a b c : ℝ, 0<a → 0<b → 0<c → a+b+c=3 →
    (a*b)^k+(b*c)^k+(c*a)^k ≤ 3} (K/2) := by
  constructor
  · intro a b c ha hb hc hs
    have h := sharp (K/2) a b c (by rw [show 2*(K/2)=K by ring,eqK]) ha hb hc
    rw [hs,div_self (by norm_num : (3:ℝ)≠0),one_rpow,mul_one] at h
    exact h
  · intro k hk
    by_contra! h
    have p : 0<2*k := by linarith [posK]
    have e : 3 < (3/2:ℝ)^(2*k) := by
      exact eqK.symm.trans_lt ((rpow_lt_rpow_left_iff (by norm_num : (1:ℝ)<3/2)).2 (by linarith : K < 2*k))
    let m := (3:ℝ)^(2*k)⁻¹
    have hm : 0<m := by unfold m; positivity
    have me : m^(2*k)=3 := rpow_inv_rpow (by norm_num) p.ne'
    have ml : m<3/2 := (rpow_lt_rpow_iff hm.le (by norm_num) p).mp (me.trans_lt e)
    obtain ⟨x,hx,hx'⟩ := exists_between ml
    have xp := hm.trans hx
    have zp : 0<3-2*x := by linarith
    have u := hk x x (3-2*x) xp xp zp (by ring)
    have v : 3<(x*x)^k := by
      rw [show x*x=x^(2:ℝ) by norm_num; ring,← rpow_mul xp.le]
      exact me.symm.trans_lt (rpow_lt_rpow hm.le hx p)
    linarith [rpow_pos_of_pos (mul_pos xp zp) k,rpow_pos_of_pos (mul_pos zp xp) k]
end Power85

#print axioms Power85.sharp
#print axioms Power85.eqK
#print axioms Power85.posK
#print axioms Power85.positive
#print axioms Power85.zero
#print axioms Power85.negative
#print axioms Power85.necessary
#print axioms Power85.q85_3
#print axioms Power85.p164_note
