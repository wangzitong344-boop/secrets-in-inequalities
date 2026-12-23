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

namespace P99

private theorem bern (n : ℕ) (w : ℝ) (h : 0 ≤ w) :
    1+(n:ℝ)*w+n*(n-1)/2*w^2+n*(n-1)*(n-2)/6*w^3 ≤ (1+w)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ (1+w)]
    have k : 0 ≤ (n:ℝ)*(n-1)*(n-2) := by
      by_cases i : n=0
      · simp [i]
      by_cases j : n=1
      · simp [j]
      have g : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    linarith only [mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+w by positivity),
      mul_nonneg k (show 0 ≤ w^4 by positivity)]

private theorem endpoint (m : ℕ) (hm : 4 ≤ m) (u v : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 1 ≤ v)
    (hp : 0 < v-1+u) :
    (1+v^2)*(1+u^2)/2 < (1+(v-1+u)/((m:ℝ)-1))^m := by
  let r := v-1+u
  let w := r/((m:ℝ)-1)
  have h : 4 ≤ (m:ℝ) := by exact_mod_cast hm
  have hr : 0 < r := hp
  have hw : 0 < w := div_pos hr (by linarith)
  have er : r=((m:ℝ)-1)*w := by unfold w; rw [mul_div_cancel₀ _ (by linarith)]
  have h1 : 0 ≤ v*u := mul_nonneg (by linarith) hu
  have h2 : v*u ≤ r := by unfold r; nlinarith
  have H : (1+v^2)*(1+u^2)/2 ≤ 1+r+r^2/2+r^3/8 := by
    have H' : (1+v^2)*(1+u^2)/2=1+r+r^2/2+(v*u)^2/2-v*u := by unfold r; ring
    rw [H']
    rcases le_total (v*u) 2 with t|t
    · nlinarith [show 0 ≤ r^3 by positivity]
    · have g := mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ r+v*u-2 by linarith)
      have f : 0 ≤ r*((r-2)^2+4) := by positivity
      linear_combination g/2+f/8
  refine lt_of_le_of_lt H (lt_of_lt_of_le ?_ (bern m w hw.le))
  rw [er]
  have k : 0 ≤ (m:ℝ)^2-2*m-3 := by nlinarith
  linarith only [hw,mul_nonneg k (show 0 ≤ ((m:ℝ)-1)*w^3 by
    exact mul_nonneg (by linarith) (by positivity)),
    mul_nonneg (show 0 ≤ (m:ℝ)-1 by linarith) (sq_nonneg w)]

private theorem pair2 (x y z t : ℝ) (ht : 0≤t) (hz : t≤z) (hy : z<y) (hx : y≤x) :
    (x^2+y^2)*(z^2+t^2) < (x^2+((y+z)/2)^2)*(((y+z)/2)^2+t^2) := by
  obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le hz
  obtain ⟨b,hb,rfl⟩ := show ∃ b : ℝ, 0<b ∧ (t+a)+b=y from ⟨y-(t+a),by linarith,by ring⟩
  obtain ⟨c,hc,rfl⟩ := exists_nonneg_add_of_le hx
  rw [← sub_pos]
  ring_nf
  positivity

private theorem pair3 (x y z t : ℝ) (ht : 0≤t) (hz : t≤z) (hy : z<y) (hx : y≤x) :
    (x^2+y^2)*(y^2+z^2)*(z^2+t^2) <
    (x^2+((y+z)/2)^2)*(2*((y+z)/2)^2)*(((y+z)/2)^2+t^2) := by
  obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le hz
  obtain ⟨b,hb,rfl⟩ := show ∃ b : ℝ, 0<b ∧ (t+a)+b=y from ⟨y-(t+a),by linarith,by ring⟩
  obtain ⟨c,hc,rfl⟩ := exists_nonneg_add_of_le hx
  rw [← sub_pos]
  ring_nf
  positivity



noncomputable def F (x : ℕ → ℝ) (i : ℕ) := x (2*i)^2+x (2*i+1)^2
noncomputable def P (n : ℕ) (x : ℕ → ℝ) := ∏ i ∈ range n,F x i
def D (n : ℕ) : Set (ℕ → ℝ) :=
  Set.Icc (fun _ => 0) (fun _ => (2:ℝ)*n-1) ∩
  ({x | ∑ i ∈ range (2*n),x i = (2:ℝ)*n-1} ∩
    ⋂ i : ℕ, {x | x (i+1) ≤ x i})

private theorem mx (n : ℕ) (hne : (D n).Nonempty) : ∃ x ∈ D n, IsMaxOn (P n) (D n) x := by
  have compact : IsCompact (D n) := by
    apply isCompact_Icc.inter_right
    apply IsClosed.inter
    · exact isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
    · exact isClosed_iInter fun i => isClosed_le (continuous_apply _) (continuous_apply _)
  apply compact.exists_isMaxOn hne
  have h : Continuous (P n) := continuous_finset_prod _ fun i _ =>
    ((continuous_apply (2*i)).pow 2).add ((continuous_apply (2*i+1)).pow 2)
  exact h.continuousOn

private theorem desc {n : ℕ} {x : ℕ → ℝ} (hx : x ∈ D n) : Antitone x :=
  antitone_nat_of_succ_le (fun i => Set.mem_iInter.mp hx.2.2 i)

private theorem localmax (n i k : ℕ) (x : ℕ → ℝ) (t : ℝ) (hx : x ∈ D n)
    (hp : 0 < P n x) (hmax : IsMaxOn (P n) (D n) x)
    (hk : 2 ≤ k) (hi : i+k ≤ n)
    (hl : t ≤ x (2*i)) (hr : x (2*(i+k)-1) ≤ t)
    (hs : ∑ j ∈ range (2*k-2), x (2*i+1+j) = (↑(2*k-2:ℕ):ℝ)*t) :
    let y := fun j => if 2*i+1 ≤ j ∧ j < 2*(i+k)-1 then t else x j
    (∏ j ∈ range k,F y (i+j)) ≤ (∏ j ∈ range k,F x (i+j)) := by
  intro y
  have hy : y ∈ D n := by
    refine ⟨⟨?_,?_⟩,?_,Set.mem_iInter.mpr ?_⟩
    · intro j
      change 0 ≤ y j
      unfold y; split
      · exact le_trans (hx.1.1 _) hr
      · exact hx.1.1 _
    · intro j
      change y j ≤ 2*(n:ℝ)-1
      unfold y; split
      · exact hl.trans (hx.1.2 _)
      · exact hx.1.2 _
    · change (∑ j ∈ range (2*n), y j) = _
      refine Eq.trans ?_ hx.2.1
      rw [show 2*n=2*i+1+(2*k-2)+(2*n-(2*(i+k)-1)) by omega, sum_range_add, sum_range_add, sum_range_add x, sum_range_add x]
      congr 1
      · congr 1
        · apply sum_congr rfl
          intro j hj
          have := mem_range.mp hj
          exact if_neg (by omega)
        · rw [hs,show (↑(2*k-2:ℕ):ℝ)*t=∑ _j ∈ range (2*k-2),t by rw [sum_const,card_range,nsmul_eq_mul]]
          apply sum_congr rfl
          intro j hj
          have := mem_range.mp hj
          exact if_pos (by omega)
      · apply sum_congr rfl
        intro j hj
        exact if_neg (by omega)
    · intro j
      change y (j+1) ≤ y j
      unfold y
      split <;> split
      · exact le_rfl
      · exact hl.trans (desc hx (by omega))
      · exact (desc hx (show 2*(i+k)-1 ≤ j+1 by omega)).trans hr
      · exact desc hx (by omega)
  have hm : P n y ≤ P n x := hmax hy
  have mul (f : ℕ → ℝ) : P n f = (∏ j ∈ range i,F f j)*(∏ j ∈ range k,F f (i+j))*
      (∏ j ∈ range (n-(i+k)),F f (i+k+j)) := by
    unfold P
    conv_lhs => rw [show n=i+k+(n-(i+k)) by omega,prod_range_add,prod_range_add]
  rw [mul y,mul x] at hm
  rw [mul x] at hp
  have al : (∏ j ∈ range i,F y j) = ∏ j ∈ range i,F x j := by
    apply prod_congr rfl
    intro j hj
    have := mem_range.mp hj
    unfold F y
    rw [if_neg (by omega),if_neg (by omega)]
  have ar : (∏ j ∈ range (n-(i+k)),F y (i+k+j)) = ∏ j ∈ range (n-(i+k)),F x (i+k+j) := by
    apply prod_congr rfl
    intro j hj
    unfold F y
    rw [if_neg (by omega),if_neg (by omega)]
  rw [al,ar] at hm
  have pos (s : Finset ℕ) (g : ℕ → ℕ) : 0 ≤ ∏ j ∈ s,F x (g j) := by
    apply prod_nonneg
    intro j _
    unfold F; positivity
  have hl' : 0 < ∏ j ∈ range i,F x j := by
    rcases (pos (range i) id).eq_or_lt with h | h
    · simp only [id_eq] at h
      rw [← h,zero_mul,zero_mul] at hp
      exact False.elim (lt_irrefl _ hp)
    exact h
  have hr' : 0 < ∏ j ∈ range (n-(i+k)),F x (i+k+j) := by
    rcases (pos (range (n-(i+k))) (fun j => i+k+j)).eq_or_lt with h | h
    · rw [← h,mul_zero] at hp
      exact False.elim (lt_irrefl _ hp)
    exact h
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hm hr') hl'



private theorem middle (n : ℕ) (x : ℕ → ℝ) (hx : x ∈ D n) (hp : 0 < P n x)
    (hmax : IsMaxOn (P n) (D n) x) :
    ∀ j : ℕ, 1 ≤ j → j+1<2*n → x j=x 1 := by
  have m := desc hx
  have p (i : ℕ) (hi : i+2≤n) : x (2*i+1) = x (2*i+2) := by
    have h1 := m (show 2*i≤2*i+1 by omega)
    have h2 := m (show 2*i+1≤2*i+2 by omega)
    have h3 := m (show 2*i+2≤2*i+3 by omega)
    by_contra h
    have g := pair2 _ _ _ _ (hx.1.1 (2*i+3)) h3 (lt_of_le_of_ne h2 (Ne.symm h)) h1
    have f := localmax n i 2 x ((x (2*i+1)+x (2*i+2))/2) hx hp hmax (by decide) hi
      (by linarith) (by rw [show 2*(i+2)-1=2*i+3 by omega]; linarith)
      (by norm_num [sum_range_succ]; ring)
    simp (disch := omega) only [prod_range_succ,prod_range_zero,one_mul,F,Nat.add_zero,if_neg,if_pos,
      show 2*(i+1)=2*i+2 by omega] at f
    exact (not_lt_of_ge f) g
  have q (i : ℕ) (hi : i+3≤n) : x (2*i+1)=x (2*i+3) := by
    have e1 := p i (by omega)
    have e2 := p (i+1) (by omega)
    rw [show 2*(i+1)=2*i+2 by omega] at e2
    have h1 := m (show 2*i≤2*i+1 by omega)
    have h2 := m (show 2*i+1≤2*i+3 by omega)
    have h3 := m (show 2*i+3≤2*i+5 by omega)
    by_contra h
    have g := pair3 _ _ _ _ (hx.1.1 (2*i+5)) h3 (lt_of_le_of_ne h2 (Ne.symm h)) h1
    have f := localmax n i 3 x ((x (2*i+1)+x (2*i+3))/2) hx hp hmax (by decide) hi
      (by linarith) (by rw [show 2*(i+3)-1=2*i+5 by omega]; linarith)
      (by norm_num [sum_range_succ]; rw [← e1,← e2]; ring)
    simp (disch := omega) only [prod_range_succ,prod_range_zero,one_mul,F,Nat.add_zero,if_neg,if_pos,
      show 2*(i+1)=2*i+2 by omega,show 2*(i+2)=2*i+4 by omega,← e1,← e2] at f
    linarith only [f,g]
  have r (i : ℕ) (hi : i+2≤n) : x (2*i+1) = x 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show 2*(i+1)+1=2*i+3 by omega,← q i (by omega)]
      exact ih (by omega)
  intro j hj hj'
  let i := (j-1)/2
  have hi : i+2≤n := by unfold i; omega
  rcases show j=2*i+1 ∨ j=2*i+2 by unfold i; omega with e|e
  · rw [e,r i hi]
  · rw [e,← p i hi,r i hi]


private theorem boundary (n : ℕ) (x y z : ℝ) (hx : y ≤ x) (hz : 0 ≤ z) (hy : z ≤ y)
    (hs : x+(2*(n:ℝ)+2)*y+z=2*(n:ℝ)+3)
    (hp : (2:ℝ)^(n+1) ≤ (x^2+y^2)*(2*y^2)^n*(y^2+z^2)) : x=1 ∧ y=1 ∧ z=0 := by
  have h : 0 < y := by
    by_contra! j
    rw [show y=0 by linarith,show z=0 by linarith] at hp
    exact (not_lt_of_ge hp) (by simp)
  have he : x=y ∧ z=0 := by
    classical
    by_contra p
    have g : 0 < x/y-1+z/y := by
      rw [sub_add_eq_add_sub,← add_div,sub_pos,lt_div_iff₀ h]
      rcases lt_or_eq_of_le hx with l|l
      · linarith
      · have : z ≠ 0 := fun e => p ⟨l.symm,e⟩
        linarith [lt_of_le_of_ne hz (Ne.symm this)]
    have ep := endpoint (2*(n+2)) (by omega) (z/y) (x/y) (by positivity) ((div_le_one h).mpr hy)
      ((one_le_div h).mpr hx) g
    have id : 1+(x/y-1+z/y)/((↑(2*(n+2):ℕ):ℝ)-1)=1/y := by
      push_cast
      have hh : 0 < 2*((n:ℝ)+2)-1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
      field_simp
      linear_combination y*hs
    rw [id,div_pow 1,one_pow,lt_div_iff₀ (by positivity)] at ep
    have e : (1+(x/y)^2)*(1+(z/y)^2)/2*y^(2*(n+2))=(x^2+y^2)*(y^2)^n*(y^2+z^2)/2 := by
      rw [pow_mul,pow_add]
      field_simp
      ring
    rw [e] at ep
    rw [mul_pow,pow_succ] at hp
    linarith only [hp,mul_lt_mul_of_pos_left ep (show (0:ℝ) < 2^n by positivity)]
  have a : (2*(n:ℝ)+3)*(y-1)=0 := by rw [he.1,he.2] at hs; linarith only [hs]
  have b := (mul_eq_zero.mp a).resolve_left (by positivity)
  exact ⟨by linarith [he.1],by linarith,he.2⟩

private theorem shape (n : ℕ) (hn : 0<n) (x : ℕ → ℝ) (hx : x ∈ D n)
    (hm : IsMaxOn (P n) (D n) x) (hp : (2:ℝ)^(n-1) ≤ P n x) :
    (∀ j, j+1<2*n → x j=1) ∧ x (2*n-1)=0 := by
  have hsum : ∑ j ∈ range (2*n),x j = 2*(n:ℝ)-1 := hx.2.1
  have m := desc hx
  match n with
  | 0 => omega
  | 1 =>
    norm_num [P,F,prod_range_succ] at hp
    norm_num [sum_range_succ] at hsum
    have h1 : 0≤x 1 := hx.1.1 1
    have h0 := m (show 0≤1 by decide)
    have hz : x 1=0 := by
      by_contra h
      have i := lt_of_le_of_ne h1 (Ne.symm h)
      nlinarith [mul_pos (i.trans_le h0) i,congrArg (fun t : ℝ => t^2) hsum]
    refine ⟨?_,hz⟩
    intro j hj
    rw [show j=0 by omega]
    linarith
  | n+2 =>
    have mid := middle (n+2) x hx (lt_of_lt_of_le (by positivity) hp) hm
    have s : x 0+(2*(n:ℝ)+2)*x 1+x (2*(n+2)-1)=2*(n:ℝ)+3 := by
      have sm : (∑ i ∈ range (2*n+2), x (1+i)) = (2*(n:ℝ)+2)*x 1 := by
        rw [sum_congr rfl (g:=fun _ => x 1) (fun i hi => mid (1+i) (by omega) (by have := mem_range.mp hi; omega)),
          sum_const,card_range,nsmul_eq_mul]
        push_cast; rfl
      rw [show 2*(n+2)=1+(2*n+2)+1 by omega,sum_range_succ,sum_range_add,sm,sum_range_one,
        show 1+(2*n+2)=2*(n+2)-1 by omega] at hsum
      push_cast at hsum
      linarith
    have pr : P (n+2) x=(x 0^2+x 1^2)*(2*x 1^2)^n*(x 1^2+x (2*(n+2)-1)^2) := by
      have pm : (∏ i ∈ range n,F x (1+i))=(2*x 1^2)^n := by
        rw [prod_congr rfl (g:=fun _ => 2*x 1^2) (by
          intro i hi
          have := mem_range.mp hi
          unfold F
          rw [mid (2*(1+i)) (by omega) (by omega),mid (2*(1+i)+1) (by omega) (by omega)]
          ring),prod_const,card_range]
      unfold P
      rw [show n+2=1+n+1 by omega,prod_range_succ,prod_range_add,pm,prod_range_one]
      unfold F
      rw [mid (2*(1+n)) (by omega) (by omega),show 2*(1+n)+1=2*(n+2)-1 by omega]
      rw [show 1+n+1=n+2 by omega]
    rw [pr,show n+2-1=n+1 by omega] at hp
    obtain ⟨h0,h1,hz⟩ := boundary n _ _ _ (m (show 0≤1 by decide)) (hx.1.1 (2*(n+2)-1)) (m (by omega)) s hp
    refine ⟨?_,hz⟩
    intro j hj
    rcases Nat.eq_zero_or_pos j with h|h
    · rw [h,h0]
    · exact (mid j h hj).trans h1



private theorem exactP (n : ℕ) (hn : 0<n) (x : ℕ → ℝ)
    (hx : (∀ j, j+1<2*n → x j=1) ∧ x (2*n-1)=0) : P n x = (2:ℝ)^(n-1) := by
  have g (i : ℕ) (hi : i ∈ range (n-1)) : F x i=2 := by
    have := mem_range.mp hi
    unfold F
    rw [hx.1 _ (by omega),hx.1 _ (by omega)]
    norm_num
  have k : F x (n-1)=1 := by
    unfold F
    rw [hx.1 _ (by omega),show 2*(n-1)+1=2*n-1 by omega,hx.2]
    norm_num
  unfold P
  conv_lhs => rw [show n=n-1+1 by omega,prod_range_succ,k,prod_congr rfl g,prod_const,card_range,mul_one]

noncomputable def optimal (n : ℕ) := fun i : ℕ => if i+1 < 2*n then (1:ℝ) else 0

theorem witness (n : ℕ) (hn : 0<n) : optimal n ∈ D n ∧ P n (optimal n) = (2:ℝ)^(n-1) := by
  have h (i : ℕ) (hi : i+1 < 2*n) : optimal n i=1 := if_pos hi
  have g : optimal n (2*n-1)=0 := if_neg (by omega)
  refine ⟨⟨⟨?_,?_⟩,?_,Set.mem_iInter.mpr ?_⟩,exactP n hn _ ⟨h,g⟩⟩
  · intro i
    change 0 ≤ optimal n i
    unfold optimal; split <;> norm_num
  · intro i
    change optimal n i ≤ 2*(n:ℝ)-1
    have : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    unfold optimal; split <;> linarith
  · change ∑ i ∈ range (2*n),optimal n i = _
    rw [show 2*n=2*n-1+1 by omega,sum_range_succ,g,add_zero,
      sum_congr rfl (g:=fun _ => (1:ℝ)) (fun i hi => h i (by have := mem_range.mp hi; omega)),
      sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_sub (by omega)]
    push_cast
    rfl
  · intro i
    change optimal n (i+1) ≤ optimal n i
    unfold optimal
    split <;> split <;> first | omega | norm_num

private theorem result (n : ℕ) (hn : 0<n) (x : ℕ → ℝ) (hx : x ∈ D n) :
    P n x ≤ (2:ℝ)^(n-1) ∧ (P n x = (2:ℝ)^(n-1) ↔ (∀ j, j+1<2*n → x j=1) ∧ x (2*n-1)=0) := by
  obtain ⟨ho,he⟩ := witness n hn
  obtain ⟨y,hy,hm⟩ := mx n ⟨optimal n,ho⟩
  have yp : (2:ℝ)^(n-1) ≤ P n y := he ▸ hm ho
  have yy := exactP n hn y (shape n hn y hy hm yp)
  refine ⟨(hm hx).trans yy.le,?_,exactP n hn x⟩
  intro h
  apply shape n hn x hx _ h.ge
  exact fun z hz => (hm hz).trans (yy.trans h.symm).le

end P99

theorem q99 (n : ℕ) (hn : 0<n) (x : ℕ → ℝ)
    (hx : ∀ i < 2*n, 0 ≤ x i) (hm : ∀ i, i+1<2*n → x (i+1) ≤ x i)
    (hs : ∑ i ∈ range (2*n), x i = 2*(n:ℝ)-1) :
    let p := ∏ i ∈ range n, (x (2*i)^2+x (2*i+1)^2)
    p ≤ (2:ℝ)^(n-1) ∧ (p = (2:ℝ)^(n-1) ↔ (∀ j, j+1<2*n → x j=1) ∧ x (2*n-1)=0) := by
  let y := fun i => if i<2*n then x i else 0
  have hy (i : ℕ) (h : i<2*n) : y i=x i := if_pos h
  have hp : P99.P n y=P99.P n x := by
    apply prod_congr rfl
    intro i hi
    have := mem_range.mp hi
    unfold P99.F
    rw [hy _ (by omega),hy _ (by omega)]
  have h : y ∈ P99.D n := by
    refine ⟨⟨?_,?_⟩,?_,Set.mem_iInter.mpr ?_⟩
    · intro i
      change 0 ≤ y i
      unfold y; split
      · exact hx _ (by omega)
      · exact le_rfl
    · intro i
      change y i ≤ 2*(n:ℝ)-1
      unfold y; split
      · rw [← hs]
        exact single_le_sum (fun j hj => hx j (mem_range.mp hj)) (mem_range.mpr (by omega))
      · have : 1 ≤ (n:ℝ) := by exact_mod_cast hn
        linarith
    · change ∑ i ∈ range (2*n), y i = _
      exact (sum_congr rfl fun i hi => hy i (mem_range.mp hi)).trans hs
    · intro i
      change y (i+1) ≤ y i
      unfold y
      split <;> split
      · exact hm _ (by omega)
      · omega
      · exact hx _ (by omega)
      · exact le_rfl
  have g := P99.result n hn y h
  rw [hp,hy _ (by omega)] at g
  refine ⟨g.1,?_,P99.exactP n hn x⟩
  intro e
  obtain ⟨hh,hz⟩ := g.2.mp e
  exact ⟨fun j hj => (hy j (by omega)).symm.trans (hh j hj),hz⟩

end VolOneA


namespace VolOneA
open Finset
theorem general99 (n : ℕ) (hn : 0<n) (x : ℕ → ℝ) (k : ℝ) (hk : 0<k)
    (hx : ∀ i < 2*n, 0 ≤ x i) (hm : ∀ i, i+1<2*n → x (i+1) ≤ x i)
    (hs : ∑ i ∈ range (2*n), x i = k) :
    let r := k/(2*(n:ℝ)-1)
    let p := ∏ i ∈ range n, (x (2*i)^2+x (2*i+1)^2)
    p ≤ (2:ℝ)^(n-1)*r^(2*n) ∧ (p = (2:ℝ)^(n-1)*r^(2*n) ↔
      (∀ j, j+1<2*n → x j=r) ∧ x (2*n-1)=0) := by
  intro r p
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have h : 0<2*(n:ℝ)-1 := by linarith
  have hr : 0<r := div_pos hk h
  have g := q99 n hn (fun i => x i/r) (fun i hi => div_nonneg (hx i hi) hr.le)
    (fun i hi => div_le_div_of_nonneg_right (hm i hi) hr.le)
    (by rw [← sum_div,hs]; unfold r; field_simp)
  dsimp only at g
  simp only [div_pow,← add_div,prod_div_distrib,prod_const,card_range,← pow_mul,
    div_le_iff₀ (pow_pos hr _),div_eq_iff (pow_pos hr _).ne',div_eq_iff hr.ne',one_mul,zero_mul] at g
  exact g
end VolOneA

#print axioms VolOneA.P99.witness
#print axioms VolOneA.q99
#print axioms VolOneA.general99
