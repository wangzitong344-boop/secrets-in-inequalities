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

theorem abel (n : ℕ) (w f : ℕ → ℝ) :
    ∑ i ∈ range n,w i*f i =
      (∑ i ∈ range n,(w i-w (i+1))*(∑ j ∈ range (i+1),f j))+w n*(∑ i ∈ range n,f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun i => (w i-w (i+1))*(∑ j ∈ range (i+1),f j)),
      sum_range_succ f]
    ring

private theorem abelStep (n : ℕ) (w f : ℕ → ℝ) :
    ∑ i ∈ range (n+1),w i*f i =
      (∑ i ∈ range n,(w i-w (i+1))*(∑ j ∈ range (i+1),f j))+w n*(∑ i ∈ range (n+1),f i) := by
  rw [sum_range_succ,abel n w f,sum_range_succ f]
  ring

private theorem abelPos (n : ℕ) (w f : ℕ → ℝ) (hw : ∀ i<n, 0≤w i)
    (hd : ∀ i, i+1<n → w (i+1) ≤ w i)
    (hf : ∀ k≤n, 0 ≤ ∑ i ∈ range k,f i) : 0 ≤ ∑ i ∈ range n,w i*f i := by
  cases n with
  | zero => simp
  | succ n =>
    rw [abelStep]
    refine add_nonneg (sum_nonneg ?_) (mul_nonneg (hw _ (by omega)) (hf _ le_rfl))
    intro i hi
    have := mem_range.mp hi
    exact mul_nonneg (sub_nonneg.mpr (hd i (by omega))) (hf _ (by omega))

theorem ex511 (n : ℕ) (x y : ℕ → ℝ) (m M : ℝ) (hy : ∀ i≤n,0≤y i)
    (hd : ∀ i<n,y (i+1)≤y i)
    (h : ∀ i≤n, m ≤ ∑ j ∈ range (i+1),x j ∧ ∑ j ∈ range (i+1),x j ≤ M) :
    m*y 0 ≤ ∑ i ∈ range (n+1),x i*y i ∧ ∑ i ∈ range (n+1),x i*y i ≤ M*y 0 := by
  have ht : ∑ i ∈ range n,(y i-y (i+1))=y 0-y n := by
    rw [sum_range_sub']
  simp_rw [mul_comm (x _) (y _)]
  rw [abelStep]
  have l : ∑ i ∈ range n,(y i-y (i+1))*m ≤
      ∑ i ∈ range n,(y i-y (i+1))*(∑ j ∈ range (i+1),x j) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (mem_range.mp hi).le).1
      (sub_nonneg.mpr (hd i (mem_range.mp hi)))
  have r : ∑ i ∈ range n,(y i-y (i+1))*(∑ j ∈ range (i+1),x j) ≤
      ∑ i ∈ range n,(y i-y (i+1))*M :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i (mem_range.mp hi).le).2
      (sub_nonneg.mpr (hd i (mem_range.mp hi)))
  rw [←sum_mul,ht] at l r
  constructor
  · linarith [mul_le_mul_of_nonneg_left (h n le_rfl).1 (hy n le_rfl)]
  · linarith [mul_le_mul_of_nonneg_left (h n le_rfl).2 (hy n le_rfl)]

theorem ex512 (n : ℕ) (a b : ℕ → ℝ) (ha : ∀ i<n,0<a i) (hb : ∀ i<n,0<b i)
    (hd : ∀ i, i+1<n → b (i+1)≤b i)
    (h : ∀ k≤n, ∏ i ∈ range k,b i ≤ ∏ i ∈ range k,a i) :
    ∑ i ∈ range n,b i ≤ ∑ i ∈ range n,a i := by
  have hf (k : ℕ) (hk : k≤n) : 0 ≤ ∑ i ∈ range k,(a i/b i-1) := by
    have ap (i) (hi : i ∈ range k) := ha i ((mem_range.mp hi).trans_le hk)
    have bp (i) (hi : i ∈ range k) := hb i ((mem_range.mp hi).trans_le hk)
    have u := Real.log_le_log (prod_pos bp) (h k hk)
    rw [Real.log_prod _ _ (fun i hi => (bp i hi).ne'),Real.log_prod _ _ (fun i hi => (ap i hi).ne')] at u
    have e : ∑ i ∈ range k,(Real.log (a i)-Real.log (b i)) ≤ ∑ i ∈ range k,(a i/b i-1) := by
      apply sum_le_sum
      intro i hi
      rw [←Real.log_div (ap i hi).ne' (bp i hi).ne']
      exact Real.log_le_sub_one_of_pos (div_pos (ap i hi) (bp i hi))
    rw [sum_sub_distrib] at e
    linarith
  have g := abelPos n b (fun i => a i/b i-1) (fun i hi => (hb i hi).le) hd hf
  rw [←sub_nonneg,←sum_sub_distrib]
  refine g.trans (sum_le_sum ?_)
  intro i hi
  rw [mul_sub,mul_div_cancel₀ _ (hb i (mem_range.mp hi)).ne',mul_one]

private theorem rootDiff (i : ℕ) :
    1/Real.sqrt (↑(i+1:ℕ)) ≤ 2*(Real.sqrt (↑(i+1:ℕ))-Real.sqrt (i:ℝ)) := by
  have p : 0 < Real.sqrt (↑(i+1:ℕ)) := by positivity
  rw [div_le_iff₀ p]
  have g := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (i+1))
  have f := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) i)
  have h : ((i+1:ℕ):ℝ)=(i:ℝ)+1 := by push_cast; rfl
  linarith [sq_nonneg (Real.sqrt (↑(i+1:ℕ))-Real.sqrt (i:ℝ))]

theorem ex513 (n : ℕ) (x : ℕ → ℝ)
    (h : ∀ k≤n, Real.sqrt k ≤ ∑ i ∈ range k,x i) :
    (1:ℝ)/4*(∑ i ∈ range n, 1/(↑(i+1:ℕ):ℝ)) ≤ ∑ i ∈ range n,(x i)^2 := by
  let w := fun i : ℕ => 1/Real.sqrt (↑(i+1:ℕ))
  have hp (i : ℕ) : 0 < w i := by unfold w; positivity
  have hd (i : ℕ) (_ : i+1<n) : w (i+1)≤w i := by
    apply one_div_le_one_div_of_le (by positivity)
    apply Real.sqrt_le_sqrt
    exact_mod_cast (show i+1 ≤ i+1+1 by omega)
  have hf (k : ℕ) (hk : k≤n) : 0 ≤ ∑ i ∈ range k,(2*x i-w i) := by
    have u : ∑ i ∈ range k,w i ≤ ∑ i ∈ range k,2*(Real.sqrt (↑(i+1:ℕ))-Real.sqrt (i:ℝ)) :=
      sum_le_sum fun i _ => rootDiff i
    rw [←mul_sum,sum_range_sub (fun i : ℕ => Real.sqrt i),Nat.cast_zero,Real.sqrt_zero] at u
    rw [sum_sub_distrib,←mul_sum]
    linarith [h k hk]
  have g := abelPos n w (fun i => 2*x i-w i) (fun i _ => (hp i).le) hd hf
  have u : ∑ i ∈ range n,2*(w i*(2*x i-w i)) ≤
      ∑ i ∈ range n,(4*(x i)^2-1/(↑(i+1:ℕ):ℝ)) := by
    apply sum_le_sum
    intro i _
    have e : (w i)^2=1/(↑(i+1:ℕ):ℝ) := by
      unfold w
      rw [div_pow,one_pow,Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg (2*x i-w i)]
  rw [←mul_sum,sum_sub_distrib,←mul_sum] at u
  linarith


theorem ex514 (n : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ i<n, (i:ℝ)*a i ≤ ∑ j ∈ range i,a j)
    (hb : ∀ i<n, (i:ℝ)*b i ≤ ∑ j ∈ range i,b j) :
    (∑ i ∈ range n,a i)*(∑ i ∈ range n,b i) ≤ n*(∑ i ∈ range n,a i*b i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n=0
    · subst n; simp
    have g := ih (fun i h => ha i (by omega)) (fun i h => hb i (by omega))
    rw [sum_range_succ,sum_range_succ,sum_range_succ]
    push_cast
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by positivity)
    have u := mul_nonneg (sub_nonneg.mpr (ha n (by omega))) (sub_nonneg.mpr (hb n (by omega)))
    linear_combination ((n:ℝ)+1)*g + u

theorem ex515 (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i≤n, 0≤x i) (hd : ∀ i<n,x (i+1)≤x i)
    (hz : x n=0) :
    Real.sqrt (∑ i ∈ range n,x i) ≤
    ∑ i ∈ range n,Real.sqrt (↑(i+1:ℕ))*(Real.sqrt (x i)-Real.sqrt (x (i+1))) := by
  let M := Real.sqrt (∑ i ∈ range n,x i)
  let w := fun i => Real.sqrt (x i)
  let d := fun i : ℕ => Real.sqrt (↑(i+1:ℕ))-Real.sqrt i
  have hw (i) : 0 ≤ w i := by unfold w; positivity
  have hwd (i) (hi : i+1<n) : w (i+1)≤w i := Real.sqrt_le_sqrt (hd i (by omega))
  have hm : 0 ≤ M := by unfold M; positivity
  have hm' : M^2=∑ i ∈ range n,x i :=
    Real.sq_sqrt (sum_nonneg fun i hi => hx i (mem_range.mp hi).le)
  have e (k : ℕ) : ∑ i ∈ range k,d i=Real.sqrt k := by
    unfold d
    rw [sum_range_sub (fun i : ℕ => Real.sqrt i),Nat.cast_zero,Real.sqrt_zero,sub_zero]
  have sq (k : ℕ) (hk : k≤n) : ∑ i ∈ range k, (w i)^2 = ∑ i ∈ range k,x i :=
    sum_congr rfl fun i hi => Real.sq_sqrt (hx i ((mem_range.mp hi).le.trans hk))
  have hf (k : ℕ) (hk : k≤n) : 0 ≤ ∑ i ∈ range k,(M*d i-w i) := by
    rw [sum_sub_distrib,←mul_sum,e,sub_nonneg]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hm',Real.sq_sqrt (by positivity)]
    have g := Finset.sum_mul_sq_le_sq_mul_sq (range k) (fun _ => (1:ℝ)) w
    simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,sq k hk] at g
    have u := sum_le_sum_of_subset_of_nonneg (range_mono hk)
      (fun i hi _ => hx i (mem_range.mp hi).le)
    linarith only [g,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) k)]
  have z := abelPos n w (fun i => M*d i-w i) (fun i _ => hw i) hwd hf
  have g : M^2 ≤ M*(∑ i ∈ range n,w i*d i) := by
    rw [mul_sum,hm',←sq n le_rfl,←sub_nonneg,←sum_sub_distrib]
    refine z.trans (sum_le_sum ?_)
    intro i _
    exact le_of_eq (by ring)
  rw [abel n w d,show w n=0 by simp [w,hz],zero_mul,add_zero] at g
  simp_rw [e] at g
  by_cases h : M=0
  · change M ≤ _
    rw [h]
    exact sum_nonneg fun i hi => mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.sqrt_le_sqrt (hd i (mem_range.mp hi))))
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hm (Ne.symm h))
  rw [←pow_two]
  simpa only [w,mul_comm] using g

theorem ex516 (n : ℕ) (a b : ℕ → ℝ) (hb : ∀ i<n,0≤b i)
    (hd : ∀ i, i+1<n → b i ≤ b (i+1))
    (hs : ∀ k≤n, ∑ i ∈ range k, (a i)^2 ≤ ∑ i ∈ range k,(b i)^2) :
    ∑ i ∈ range n,a i ≤ ∑ i ∈ range n,b i := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have h₁ : 0 ≤ ∑ i ∈ range (n+1), b i*(b i-a i) := by
        have g : ∑ i ∈ range (n+1),((b i)^2-(a i)^2) ≤
            ∑ i ∈ range (n+1),2*(b i*(b i-a i)) := by
          apply sum_le_sum
          intro i _
          linarith [sq_nonneg (a i-b i)]
        rw [sum_sub_distrib,←mul_sum] at g
        linarith [hs _ le_rfl]
      rw [abelStep] at h₁
      have h₂ : ∑ i ∈ range n,(b i-b (i+1))*(∑ j ∈ range (i+1),(b j-a j)) ≤ 0 := by
        apply sum_nonpos
        intro i hi
        have u := mem_range.mp hi
        apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hd i (by omega)))
        rw [sum_sub_distrib,sub_nonneg]
        exact ih _ (by omega) (fun j h => hb j (by omega)) (fun j h => hd j (by omega))
          (fun j h => hs j (by omega))
      rw [sum_sub_distrib (s := range (n+1))] at h₁
      rcases (hb n (by omega)).eq_or_lt with he|he
      · have hz : ∀ i≤n,b i=0 := by
          intro i hi
          induction hi using Nat.decreasingInduction with
          | self => exact he.symm
          | of_succ i hi hi' => linarith [hb i (by omega),hd i (by omega)]
        have e : ∑ i ∈ range (n+1),(b i)^2=0 := sum_eq_zero fun i hi => by
          rw [hz i (by have := mem_range.mp hi;omega)]; norm_num
        apply sum_le_sum
        intro i hi
        have v := single_le_sum (f := fun i => (a i)^2) (fun i _ => sq_nonneg _) hi
        have g : (a i)^2≤0 := v.trans ((hs (n+1) le_rfl).trans e.le)
        exact le_of_sq_le_sq (g.trans (sq_nonneg _)) (hb i (mem_range.mp hi))
      · apply sub_nonneg.mp
        exact nonneg_of_mul_nonneg_right (by linarith) he



theorem ex517 (n : ℕ) (hn : 2≤n) (x y : ℕ → ℝ) (hx : ∀ i<n, -1<x i ∧ x i<1)
    (h₁ : ∀ i j, i<j → j<n → x i<x j)
    (h₂ : ∀ i, i+1<n → y i<y (i+1))
    (hs : ∑ i ∈ range n,x i = ∑ i ∈ range n,(x i)^13) :
    ∑ i ∈ range n,(x i)^13*y i < ∑ i ∈ range n,x i*y i := by
  let f := fun i => (x i)^13-x i
  have g : ∑ i ∈ range n,f i=0 := by unfold f;rw [sum_sub_distrib,hs,sub_self]
  have sign (i : ℕ) (hi : i<n) : (x i)^12 < 1 := by
    have u := hx i hi
    rw [show (12:ℕ)=2*6 by rfl,pow_mul]
    exact pow_lt_one₀ (sq_nonneg _) (by nlinarith) (by decide)
  have hp (k : ℕ) (hk : 0<k) (hk' : k<n) : 0 < ∑ i ∈ range k,f i := by
    by_cases e : ∀ i<k,x i<0
    · apply sum_pos _ (nonempty_range_iff.mpr hk.ne')
      intro i hi
      have h := mem_range.mp hi
      unfold f
      rw [show (13:ℕ)=12+1 by rfl,pow_succ]
      nlinarith [e i h,sign i (by omega)]
    push_neg at e
    obtain ⟨j,hj,hxj⟩ := e
    have sub := range_mono hk'.le
    have lt : ∑ i ∈ range n \ range k,f i < 0 := by
      apply sum_neg _ ⟨k,mem_sdiff.mpr ⟨mem_range.mpr hk',by simp⟩⟩
      intro i hi
      obtain ⟨u,v⟩ := mem_sdiff.mp hi
      rw [mem_range] at u v
      have t := h₁ j i (by omega) u
      unfold f
      rw [show (13:ℕ)=12+1 by rfl,pow_succ]
      nlinarith [sign i u]
    linarith [sum_sdiff sub (f := f)]
  cases n with
  | zero => omega
  | succ n =>
    have t : ∑ i ∈ range (n+1), y i*f i < 0 := by
      rw [abelStep,g,mul_zero,add_zero]
      apply sum_neg _ (nonempty_range_iff.mpr (by omega))
      intro i hi
      have j := mem_range.mp hi
      exact mul_neg_of_neg_of_pos (sub_neg.mpr (h₂ i (by omega))) (hp _ (by omega) (by omega))
    unfold f at t
    simp only [mul_sub,sum_sub_distrib] at t
    simp_rw [mul_comm _ (y _)]
    exact sub_neg.mp t

theorem ex521 (n : ℕ) (hn : 0<n) (a : ℕ → ℝ) (ha : ∀ i<n,0<a i) :
    n * (∏ i ∈ range n,a i)^((n:ℝ)⁻¹) ≤ ∑ i ∈ range n,a i := by
  let m := (∏ i ∈ range n,a i)^((n:ℝ)⁻¹)
  have hp : 0 < ∏ i ∈ range n,a i := prod_pos fun i hi => ha i (mem_range.mp hi)
  have hm : 0<m := by unfold m; positivity
  have e : m^n=∏ i ∈ range n,a i := Real.rpow_inv_natCast_pow hp.le hn.ne'
  have h : ∑ i ∈ range n,(Real.log (a i)-Real.log m) ≤ ∑ i ∈ range n,(a i/m-1) := by
    apply sum_le_sum
    intro i hi
    have p := ha i (mem_range.mp hi)
    rw [←Real.log_div p.ne' hm.ne']
    exact Real.log_le_sub_one_of_pos (div_pos p hm)
  rw [sum_sub_distrib,sum_sub_distrib,←Real.log_prod _ _ (fun i hi => (ha i (mem_range.mp hi)).ne'),
    ←e,Real.log_pow,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,sub_self,
    ←sum_div,mul_one,sub_nonneg,le_div_iff₀ hm] at h
  exact h


private lemma bound526 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hs : a+b+c+d=4) (h : (a-c)*(b-d)≤0) :
    a^2*b*c+b^2*c*d+c^2*d*a+d^2*a*b ≤ 4 := by
  have g : (a+b)*(c+d) ≤ 4 := by nlinarith [congrArg (fun t : ℝ => t^2) hs,sq_nonneg (a+b-c-d)]
  have j : 0≤(a+b)*(c+d) := by positivity
  have e : (a*c+b*d)*(a*d+b*c) ≤ 4 := by
    nlinarith [sq_nonneg ((a*c+b*d)-(a*d+b*c)),mul_self_le_mul_self j g]
  linarith only [e,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hc) h]

theorem ex526 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hs : a+b+c+d=4) :
    a^2*b*c+b^2*c*d+c^2*d*a+d^2*a*b ≤ 4 := by
  rcases le_total ((a-c)*(b-d)) 0 with h|h
  · exact bound526 a b c d ha hb hc hd hs h
  · linarith only [bound526 b c d a hb hc hd ha (by linarith) (by linarith)]

private noncomputable def L (m p : ℝ) := (m^2+2*m*p-p^2)/(m+2*p)^2

private theorem pair527 (a b p : ℝ) (ha : 0<a) (hb : 0<b) (hp : 0<p) :
    L (a+b) p ≤ (a/(a+p))^2+(b/(b+p))^2 := by
  let u := p/(a+p)
  let v := p/(b+p)
  let q := p/(a+b+2*p)
  have e : u*v=q*(u+v) := by unfold u v q;field_simp;ring
  have f : L (a+b) p=2-(1+q)^2 := by unfold L q;field_simp;ring
  have g : a/(a+p)=1-u := by unfold u;field_simp
  have j : b/(b+p)=1-v := by unfold v;field_simp
  rw [g,j,f]
  linarith only [e,sq_nonneg (u+v-1-q)]

private theorem Lsum (m p : ℝ) (hm : 0<m) (hp : 0<p) : 4/9 ≤ L m p + L p m := by
  unfold L
  rw [div_add_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show 0 ≤ (m-p)^2*(11*(m+p)^2+10*m*p) by positivity]

private theorem bound527 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : (a-c)*(b-d)≤0) :
    4/9 ≤ (a/(a+b+c))^2+(b/(b+c+d))^2+(c/(c+d+a))^2+(d/(d+a+b))^2 := by
  have e : (a/(a+(c+d)))^2+(c/(c+(a+b)))^2 ≤ (a/(a+b+c))^2+(c/(c+d+a))^2 := by
    rw [show a+(c+d)=c+d+a by ring,show c+(a+b)=a+b+c by ring]
    simp only [div_pow]
    suffices 0 ≤ (a^2-c^2)*(1/(a+b+c)^2-1/(c+d+a)^2) by
      simp only [div_eq_mul_inv,one_mul] at *
      linarith
    rw [div_sub_div _ _ (by positivity) (by positivity),←mul_div_assoc]
    apply div_nonneg _ (by positivity)
    linarith only [mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ (a+c)*(2*a+2*c+b+d) by positivity)]
  have u := pair527 a b (c+d) ha hb (by positivity)
  have v := pair527 c d (a+b) hc hd (by positivity)
  rw [show b+(c+d)=b+c+d by ring] at u
  rw [show d+(a+b)=d+a+b by ring] at v
  linarith only [u,v,e,Lsum (a+b) (c+d) (by positivity) (by positivity)]

theorem ex527 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    4/9 ≤ (a/(a+b+c))^2+(b/(b+c+d))^2+(c/(c+d+a))^2+(d/(d+a+b))^2 := by
  rcases le_total ((a-c)*(b-d)) 0 with h|h
  · exact bound527 a b c d ha hb hc hd h
  · linarith only [bound527 b c d a hb hc hd ha (by linarith)]



private theorem reorder (x y z a b c : ℝ)
    (h₁ : (x≤y ∧ a≤b) ∨ (y≤x ∧ b≤a))
    (h₂ : (y≤z ∧ b≤c) ∨ (z≤y ∧ c≤b))
    (h₃ : (z≤x ∧ c≤a) ∨ (x≤z ∧ a≤c)) :
    y*a+z*b+x*c ≤ x*a+y*b+z*c := by
  have p (i j k l : ℝ) (hi : i≤j) (hk : k≤l) : 0 ≤ (j-i)*(l-k) :=
    mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hk)
  rcases h₁ with ⟨u,v⟩|⟨u,v⟩ <;> rcases h₂ with ⟨r,t⟩|⟨r,t⟩ <;> rcases h₃ with ⟨s,w⟩|⟨s,w⟩
  all_goals
    first
    | have e : x=y := by linarith
      have f : x=z := by linarith
      rw [←e,←f]
    | linarith only [p _ _ _ _ u v,p _ _ _ _ u t,p _ _ _ _ u w,p _ _ _ _ r v,p _ _ _ _ r t,
        p _ _ _ _ r w,p _ _ _ _ s v,p _ _ _ _ s t,p _ _ _ _ s w]

theorem ex522 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h₁ : a+b>c) (h₂ : b+c>a) (h₃ : c+a>b) :
    0 ≤ a^2*b*(a-b)+b^2*c*(b-c)+c^2*a*(c-a) := by
  have aux (x y z : ℝ) (hz : 0<z) (h : z<x+y) :
      (x^2+y*z≤y^2+z*x ∧ -(y*z)≤-(z*x)) ∨ (y^2+z*x≤x^2+y*z ∧ -(z*x)≤-(y*z)) := by
    rcases le_total x y with u|u
    · left; constructor <;> nlinarith
    · right; constructor <;> nlinarith
  have g := reorder _ _ _ _ _ _ (aux a b c hc h₁) (aux b c a ha h₂) (aux c a b hb h₃)
  linarith only [g]

theorem ex523 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    a+b+c ≤ (a^2+b*c)/(b+c)+(b^2+c*a)/(c+a)+(c^2+a*b)/(a+b) := by
  have aux (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
      (x^2≤y^2 ∧ 1/(y+z)≤1/(z+x)) ∨ (y^2≤x^2 ∧ 1/(z+x)≤1/(y+z)) := by
    rcases le_total x y with u|u
    · exact Or.inl ⟨by nlinarith,one_div_le_one_div_of_le (by positivity) (by linarith)⟩
    · exact Or.inr ⟨by nlinarith,one_div_le_one_div_of_le (by positivity) (by linarith)⟩
  have g := reorder _ _ _ _ _ _ (aux a b c ha hb hc) (aux b c a hb hc ha) (aux c a b hc ha hb)
  have e (x y : ℝ) (hx : 0<x) (hy : 0<y) : x^2*(1/(x+y))+x*y*(1/(x+y))=x := by
    field_simp
    ring
  simp only [div_eq_mul_inv,one_mul] at *
  have u := e b c hb hc
  have v := e c a hc ha
  have w := e a b ha hb
  simp only [div_eq_mul_inv,one_mul] at u v w
  linarith only [g,u,v,w]

theorem ex524 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (a+b)/(a+c)+(a+c)/(b+c)+(b+c)/(a+b) ≤ a/b+b/c+c/a := by
  have step (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) (h : z≤x) (j : z≤y) :
      (x+y)/(x+z)+(x+z)/(y+z)+(y+z)/(x+y) ≤ x/y+y/z+z/x := by
    have e (u v w : ℝ) (hu : 0<u) (hv : 0<v) (hw : 0<w) :
        u/v+v/w+w/u-3 = (u-v)^2/(u*v)+(u-w)*(v-w)/(u*w) := by field_simp;ring
    have f := e x y z hx hy hz
    have g := e (x+z) (y+z) (x+y) (by positivity) (by positivity) (by positivity)
    rw [show x+z-(y+z)=x-y by ring,show x+z-(x+y)=z-y by ring,
      show y+z-(x+y)=z-x by ring, show (z-y)*(z-x)=(x-z)*(y-z) by ring] at g
    have p : (x-y)^2/((x+z)*(y+z)) ≤ (x-y)^2/(x*y) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
    have q : (x-z)*(y-z)/((x+z)*(x+y)) ≤ (x-z)*(y-z)/(x*z) :=
      div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr j)) (by positivity) (by nlinarith)
    linarith only [f,g,p,q]
  rcases le_total c a with h|h
  · rcases le_total c b with j|j
    · exact step a b c ha hb hc h j
    · have g := step c a b hc ha hb j (j.trans h)
      rw [add_comm c a,add_comm c b] at g
      linarith only [g]
  · rcases le_total a b with j|j
    · have g := step b c a hb hc ha j h
      rw [add_comm b a,add_comm c a] at g
      linarith only [g]
    · have g := step c a b hc ha hb (j.trans h) j
      rw [add_comm c a,add_comm c b] at g
      linarith only [g]

theorem ex525 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    (a+b)/(b+c)+(b+c)/(c+a)+(c+a)/(a+b) ≤ (a+b+c)^2/(a*b+b*c+c*a) := by
  have aux (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
      (y*z/(y+z)≤z*x/(z+x) ∧ y+z≤z+x) ∨ (z*x/(z+x)≤y*z/(y+z) ∧ z+x≤y+z) := by
    rcases le_total y x with h|h
    · left
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact ⟨by linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg z)],by linarith⟩
    · right
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact ⟨by linarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg z)],by linarith⟩
  have g := reorder _ _ _ _ _ _ (aux a b c ha hb hc) (aux b c a hb hc ha) (aux c a b hc ha hb)
  rw [div_mul_cancel₀ _ (show b+c ≠ 0 by positivity),div_mul_cancel₀ _ (show c+a ≠ 0 by positivity),
    div_mul_cancel₀ _ (show a+b ≠ 0 by positivity)] at g
  have e (x y z : ℝ) (hy : 0<y) (hz : 0<z) :
      (x+y)/(y+z)*(x*y+y*z+z*x)=x*(x+y)+y*z/(y+z)*(x+y) := by
    field_simp
    ring
  rw [le_div_iff₀ (by positivity),add_mul,add_mul]
  have v := e b c a hc ha
  have w := e c a b ha hb
  rw [show b*c+c*a+a*b=a*b+b*c+c*a by ring] at v
  rw [show c*a+a*b+b*c=a*b+b*c+c*a by ring] at w
  rw [e a b c hb hc,v,w]
  linarith only [g]

#print axioms VolOneA.abel
#print axioms VolOneA.ex511
#print axioms VolOneA.ex512
#print axioms VolOneA.ex513
#print axioms VolOneA.ex514
#print axioms VolOneA.ex515
#print axioms VolOneA.ex516
#print axioms VolOneA.ex517
#print axioms VolOneA.ex521
#print axioms VolOneA.ex526
#print axioms VolOneA.ex527
#print axioms VolOneA.ex522
#print axioms VolOneA.ex523
#print axioms VolOneA.ex524
#print axioms VolOneA.ex525
