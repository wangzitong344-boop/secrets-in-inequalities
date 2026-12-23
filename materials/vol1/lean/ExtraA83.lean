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

namespace Note83
theorem false_three :
    1/(4-(3/2:ℝ)*(3/2))+1/(4-3/2*0)+1/(4-0*3/2)>1 := by norm_num

private theorem bm (m : ℕ) (h : 0<m) (t : ℝ) (ht : 0≤t) (hu : t≤1) :
    t^m*(1+(m:ℝ)*(1-t)) ≤ 1-(1-t)^2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : m=0
    · subst m; norm_num; linarith
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih (by omega),show 0 ≤ (m+1:ℝ)*t^m*(1-t)^2 by positivity]

private theorem bw (m : ℕ) (h : 3≤m) (t : ℝ) (ht : 0<t) (hu : t≤1) :
    ((m:ℝ)+2)*((1+((m:ℝ)+1)*(1-t))*t^m) ≤ (m:ℝ)+3 := by
  have ip : 0 < (m:ℝ)+3 := by positivity
  have h' : 3≤(m:ℝ) := by exact_mod_cast h
  have inv : 1+(1-t)+(1-t)^2 ≤ 1/t := by
    rw [le_div_iff₀ ht]
    linarith only [show 0 ≤ (1-t)^3 from pow_nonneg (sub_nonneg.mpr hu) _]
  have h1 := one_add_mul_le_pow (show -2 ≤ (1-t)+(1-t)^2 by nlinarith) m
  have h2 := pow_le_pow_left₀ (show 0 ≤ 1+((1-t)+(1-t)^2) by nlinarith)
    (show 1+((1-t)+(1-t)^2) ≤ 1/t by linarith) m
  rw [div_pow,one_pow] at h2
  have g : ((m:ℝ)+2)*(1+((m:ℝ)+1)*(1-t)) ≤ ((m:ℝ)+3)*(1/t^m) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h1.trans h2) ip.le)
    linarith only [sq_nonneg t,mul_nonneg (show 0 ≤ ((m:ℝ)+3)*m-1 by nlinarith) (sq_nonneg (1-t))]
  rw [← mul_assoc,← le_div_iff₀ (by positivity)]
  convert g using 1
  ring


set_option maxHeartbeats 25000000

private theorem sort4 (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (sw1 : ∀ a b c d, F a b c d = F b a c d)
    (sw2 : ∀ a b c d, F a b c d = F a c b d)
    (sw3 : ∀ a b c d, F a b c d = F a b d c)
    (ok : ∀ x y z w : ℝ, 0≤x → 0≤y → 0≤z → 0≤w →
      0 ≤ F (x+y+z+w) (y+z+w) (z+w) w)
    (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    0 ≤ F a b c d := by
  have h0 (p q r s : ℝ) (e : q≤p) (f : r≤q) (g : s≤r) (h : 0≤s) : 0≤F p q r s := by
    convert ok (p-q) (q-r) (r-s) s (sub_nonneg.mpr e) (sub_nonneg.mpr f)
      (sub_nonneg.mpr g) h using 2
    all_goals ring
  have h1 (p q r s : ℝ) (e : r≤p) (f : r≤q) (g : s≤r) (h : 0≤s) : 0≤F p q r s := by
    rcases le_total p q with l|l
    · rw [sw1]; exact h0 _ _ _ _ l e g h
    exact h0 _ _ _ _ l f g h
  have h2 (p q r s : ℝ) (e : q≤p) (f : s≤p) (g : s≤q) (i : s≤r) (h : 0≤s) : 0≤F p q r s := by
    rcases le_total q r with l|l
    · rw [sw2]; exact h1 _ _ _ _ e l g h
    exact h1 _ _ _ _ (l.trans e) l i h
  have h3 (p q r s : ℝ) (f : s≤p) (g : s≤q) (i : s≤r) (h : 0≤s) : 0≤F p q r s := by
    rcases le_total p q with l|l
    · rw [sw1]; exact h2 _ _ _ _ l g f i h
    exact h2 _ _ _ _ l f g i h
  have h4 (p q r s : ℝ) (f : r≤p) (g : r≤q) (i : 0≤r) (h : 0≤s) : 0≤F p q r s := by
    rcases le_total r s with l|l
    · rw [sw3]; exact h3 _ _ _ _ f g l i
    exact h3 _ _ _ _ (l.trans f) (l.trans g) l h
  have h5 (p q r s : ℝ) (f : q≤p) (g : 0≤q) (i : 0≤r) (h : 0≤s) : 0≤F p q r s := by
    rcases le_total q r with l|l
    · rw [sw2]; exact h4 _ _ _ _ f l g h
    exact h4 _ _ _ _ (l.trans f) l i h
  rcases le_total a b with l|l
  · rw [sw1]; exact h5 _ _ _ _ l ha hc hd
  exact h5 _ _ _ _ l hb hc hd

private theorem sort3 (F : ℝ → ℝ → ℝ → ℝ)
    (sw1 : ∀ a b c, F a b c = F b a c)
    (sw2 : ∀ a b c, F a b c = F a c b)
    (ok : ∀ x y z : ℝ, 0≤x → 0≤y → 0≤z → 0 ≤ F (x+y+z) (y+z) z)
    (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ F a b c := by
  have h0 (p q r : ℝ) (e : q≤p) (f : r≤q) (g : 0≤r) : 0≤F p q r := by
    convert ok (p-q) (q-r) r (sub_nonneg.mpr e) (sub_nonneg.mpr f) g using 2
    all_goals ring
  have h1 (p q r : ℝ) (e : r≤p) (f : r≤q) (g : 0≤r) : 0≤F p q r := by
    rcases le_total p q with l|l
    · rw [sw1]; exact h0 _ _ _ l e g
    exact h0 _ _ _ l f g
  have h2 (p q r : ℝ) (e : q≤p) (f : 0≤q) (g : 0≤r) : 0≤F p q r := by
    rcases le_total q r with l|l
    · rw [sw2]; exact h1 _ _ _ e l f
    exact h1 _ _ _ (l.trans e) l g
  rcases le_total a b with l|l
  · rw [sw1]; exact h2 _ _ _ l ha hc
  exact h2 _ _ _ l hb hc

private theorem p83 (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0 ≤ 3*(a+b+c)^3-64*a*b*c := by
  exact sort3 (fun a b c => 3*(a+b+c)^3-64*a*b*c)
    (by intros; ring) (by intros; ring) (by intros; ring_nf; positivity) a b c ha hb hc


private theorem quad83 (x y z t : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (ht : 0≤t)
    (p : x+y≤3) (q : x+z≤3) (r : x+t≤3) (u : y+z≤3) (v : y+t≤3) (w : z+t≤3)
    (e : x+y+z+t+(x^2+y^2+z^2+t^2)≤8) :
    1/(5-x)+1/(5-y)+1/(5-z)+1/(5-t)≤1 := by
  let A := fun i : ℝ => (1-i)*(i+2)
  let B := fun i : ℝ => 1/((5-i)*(i+2))
  have pair (i j : ℝ) (pi : 0 ≤ i) (pj : 0≤j) (hij : i+j≤3) :
      0≤(A i-A j)*(B i-B j) := by
    have a : 0<5-i := by linarith
    have b : 0<5-j := by linarith
    unfold A B
    rw [div_sub_div _ _ (by positivity) (by positivity),← mul_div_assoc]
    apply div_nonneg _ (by positivity)
    linarith only [mul_nonneg (show 0 ≤ (i-j)^2*(1+i+j) by positivity)
      (show 0 ≤ 3-i-j by linarith)]
  have id (i : ℝ) (pi : 0 ≤ i) (hi : i≤3) : A i*B i=1-4*(1/(5-i)) := by
    have a : 0<5-i := by linarith
    unfold A B
    field_simp
    ring
  have l : 0≤A x+A y+A z+A t := by unfold A; linarith only [e]
  have m : 0≤B x+B y+B z+B t := by
    unfold B
    have a : 0<5-x := by linarith
    have b : 0<5-y := by linarith
    have c : 0<5-z := by linarith
    have d : 0<5-t := by linarith
    positivity
  linarith only [mul_nonneg l m,pair _ _ hx hy p,pair _ _ hx hz q,pair _ _ hx ht r,
    pair _ _ hy hz u,pair _ _ hy ht v,pair _ _ hz ht w,id x hx (by linarith),
    id y hy (by linarith),id z hz (by linarith),id t ht (by linarith)]

private theorem base4 (a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (h : a+b+c+d=4) :
    1/(5-a*b*c)+1/(5-b*c*d)+1/(5-c*d*a)+1/(5-d*a*b)≤1 := by
  have g := sort4 (fun a b c d => (a+b+c+d)^6-8*(a+b+c+d)^3*(a*b*c+b*c*d+c*d*a+d*a*b)-512*((a*b*c)^2+(b*c*d)^2+(c*d*a)^2+(d*a*b)^2)) (by intros; ring) (by intros; ring)
    (by intros; ring) (by intros; ring_nf; ring_nf; positivity) a b c d ha hb hc hd
  dsimp only at g
  rw [h] at g
  have pair (x y z t : ℝ) (p : 0≤x) (q : 0≤y) (r : 0≤z) (u : 0≤t)
      (e : x+y+z+t=4) : x*y*z+y*z*t≤3 := by
    have l := p83 y z (x+t) q r (add_nonneg p u)
    rw [show y+z+(x+t)=4 by linarith] at l
    linarith only [l]
  apply quad83 _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)
  · linarith only [pair a b c d ha hb hc hd (by linarith)]
  · linarith only [pair b a c d hb ha hc hd (by linarith)]
  · linarith only [pair c a b d hc ha hb hd (by linarith)]
  · linarith only [pair b c d a hb hc hd ha (by linarith)]
  · linarith only [pair c b d a hc hb hd ha (by linarith)]
  · linarith only [pair c a d b hc ha hd hb (by linarith)]
  · linarith only [g]


private theorem lift4 (a b c d k : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (h : a+b+c+d=4) (hk : 5≤k) :
    1/(k-a*b*c)+1/(k-b*c*d)+1/(k-c*d*a)+1/(k-d*a*b) ≤ 4/(k-1) := by
  have pp : 0 < k-1 := by linarith
  have g (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hs : x+y+z≤4) :
      1/(k-x*y*z)-1/(k-1) ≤ 16/(k-1)^2*(1/(5-x*y*z)-1/4) := by
    have v := p83 x y z hx hy hz
    have j : 0 < 5-x*y*z := by
      linarith only [v,pow_le_pow_left₀ (show 0 ≤ x+y+z by positivity) hs 3]
    have i : 0 < k-x*y*z := by linarith
    rw [div_sub_div _ _ i.ne' pp.ne',div_sub_div _ _ j.ne' (by norm_num),← mul_div_assoc,
        div_mul_eq_mul_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show 0 ≤ (k-1)*(k-5)*(x*y*z-1)^2 from
      mul_nonneg (mul_nonneg pp.le (by linarith)) (sq_nonneg _)]
  rw [show (4:ℝ)/(k-1)=4*(1/(k-1)) by ring]
  linarith only [g a b c ha hb hc (by linarith),g b c d hb hc hd (by linarith),g c d a hc hd ha (by linarith),
    g d a b hd ha hb (by linarith),
    mul_le_mul_of_nonneg_left (base4 a b c d ha hb hc hd h) (show 0 ≤ 16/(k-1)^2 by positivity)]

private theorem four (s : Finset ℕ) (x : ℕ → ℝ) (k : ℝ)
    (h : s.card=4) (ha : ∀ i ∈ s, 0≤x i) (hs : ∑ i ∈ s,x i=4) (hk : 5≤k) :
    ∑ i ∈ s,1/(k-∏ j ∈ s.erase i,x j) ≤ 4/(k-1) := by
  obtain ⟨a,t,at',rfl,ht⟩ := card_eq_succ.mp h
  obtain ⟨b,r,br,rfl,hr⟩ := card_eq_succ.mp ht
  obtain ⟨c,q,cq,rfl,hq⟩ := card_eq_succ.mp hr
  obtain ⟨d,rfl⟩ := card_eq_one.mp hq
  simp only [mem_insert,mem_singleton,not_or] at at' br cq
  obtain ⟨ab,ac,ad⟩ := at'
  obtain ⟨bc,bd⟩ := br
  have cd := cq
  simp [ab,ac,ad,bc,bd,cd] at ha hs
  have g := lift4 (x a) (x b) (x c) (x d) k ha.1 ha.2.1 ha.2.2.1 ha.2.2.2 (by linarith) hk
  simp [ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd,
    erase_insert,erase_insert_of_ne]
  convert g using 1
  ring



private theorem scalar (m : ℕ) (hm : 3≤m) (t k w : ℝ) (ht : 0≤t) (hu : t≤1)
    (he : w=(1+((m:ℝ)+1)*(1-t))*t^m) (hk : (m:ℝ)+3≤k) (hl : w<k) :
    ((m:ℝ)+1)/(k-w)+1/(k-t^(m+1)) ≤ ((m:ℝ)+2)/(k-1) := by
  have hm' : 3 ≤ (m:ℝ) := by exact_mod_cast hm
  have h1 := bm m (by omega) t ht hu
  have h2 : w-1 ≤ 1-t := by
    rw [he]
    linarith only [h1,mul_le_mul_of_nonneg_left (show t^m ≤ 1 from pow_le_one₀ ht hu) (sub_nonneg.mpr hu),sq_nonneg (1-t)]
  have h3 : 1-t^(m+1) ≤ ((m:ℝ)+1)*(1-t) := by
    have b := one_add_mul_le_pow (show -2 ≤ t-1 by linarith) (m+1)
    rw [Nat.cast_succ,show 1+(t-1)=t by ring] at b
    linarith only [b]
  have tt : t^(m+1) ≤ 1 := pow_le_one₀ ht hu
  have h4 := mul_le_mul h2 h3 (sub_nonneg.mpr tt) (sub_nonneg.mpr hu)
  have h5 : ((m:ℝ)+2)*(1-t)^2 ≤ ((m:ℝ)+2)-((m:ℝ)+1)*w-t^(m+1) := by
    rw [he,pow_succ t]
    linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ (m:ℝ)+2 by positivity)]
  have iw : 0 < k-w := by linarith
  have iq : 0 < k-t^(m+1) := by linarith
  rw [div_add_div _ _ iw.ne' iq.ne',div_le_div_iff₀ (by positivity) (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left h4 (show 0 ≤ (m:ℝ)+2 by positivity),
    mul_le_mul_of_nonneg_left h5 (show 0 ≤ k-1 by linarith),
    mul_le_mul_of_nonneg_right (show (m:ℝ)+1 ≤ k-1 by linarith)
      (show 0 ≤ ((m:ℝ)+2)*(1-t)^2 by positivity)]

private theorem avg (s : Finset ℕ) (x : ℕ → ℝ) (ha : ∀ i ∈ s, 0≤x i) (hp : 0 < s.card)
    (hs : ∑ i ∈ s,x i = (s.card:ℝ)) : ∏ i ∈ s,x i ≤ 1 := by
  have hl : 0 < (s.card:ℝ) := by exact_mod_cast hp
  have h := Real.geom_mean_le_arith_mean s (fun _ => 1) x (by intros; norm_num) (by simpa using hl) ha
  simp only [Real.rpow_one,sum_const,nsmul_eq_mul,mul_one,one_mul,hs,div_self hl.ne'] at h
  apply (Real.rpow_le_rpow_iff (prod_nonneg ha) zero_le_one (inv_pos.mpr hl)).mp
  rwa [Real.one_rpow]



theorem general (n : ℕ) (hn : 4≤n) (s : Finset ℕ) (x : ℕ → ℝ) (k : ℝ)
    (h : s.card=n) (ha : ∀ i ∈ s, 0≤x i) (hs : ∑ i ∈ s,x i=n) (hk : (n:ℝ)+1≤k) :
    ∑ i ∈ s,1/(k-∏ j ∈ s.erase i,x j) ≤ (n:ℝ)/(k-1) := by
  induction n, hn using Nat.le_induction generalizing s x k with
  | base =>
    norm_num at hs hk ⊢
    simpa using four s x k h ha hs hk
  | succ n hn ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have hm : 3≤m := by omega
    have hm' : 3≤(m:ℝ) := by exact_mod_cast hm
    push_cast at hs hk ⊢
    obtain ⟨j,hj,hmax⟩ := exists_max_image s x (card_pos.mp (by omega))
    let r := s.erase j
    have hr : r.card=m+1 := by unfold r; rw [card_erase_of_mem hj,h]; omega
    have hp : 1≤x j := by
      have p := sum_le_card_nsmul s x (x j) hmax
      rw [h,hs,nsmul_eq_mul] at p
      push_cast at p
      nlinarith
    have hrx (i : ℕ) (hi : i∈r) := ha i (mem_of_mem_erase hi)
    have e : ∑ i ∈ r,x i + x j = (m:ℝ)+1+1 := (sum_erase_add _ _ hj).trans hs
    let t := (∑ i ∈ r,x i)/((m:ℝ)+1)
    have ht : 0≤t := div_nonneg (sum_nonneg hrx) (by positivity)
    have hu : t≤1 := (div_le_one (by positivity : 0<(m:ℝ)+1)).mpr (by linarith)
    have et : t*((m:ℝ)+1)=∑ i ∈ r,x i := div_mul_cancel₀ _ (by positivity)
    let w := x j*t^m
    have ew : w=(1+((m:ℝ)+1)*(1-t))*t^m := by
      unfold w
      congr 1
      linarith
    have kp : 0<k := by linarith
    rcases ht.eq_or_lt with ht0 | ht
    · have er : ∑ i ∈ r,x i=0 := by rw [← et,← ht0,zero_mul]
      have b (i : ℕ) (hi : i∈s) : (∏ j ∈ s.erase i,x j)=0 := by
        obtain ⟨l,hl⟩ := card_pos.mp (show 0<(r.erase i).card by
          by_cases p : i∈r
          · rw [card_erase_of_mem p]; omega
          · rw [erase_eq_of_not_mem p]; omega)
        exact prod_eq_zero (mem_erase.mpr ⟨(mem_erase.mp hl).1,mem_of_mem_erase (mem_of_mem_erase hl)⟩)
          ((sum_eq_zero_iff_of_nonneg hrx).mp er l (mem_of_mem_erase hl))
      simp only [sum_congr rfl (fun i hi => show 1/(k-∏ j ∈ s.erase i,x j)=1/k by rw [b i hi,sub_zero]),
        sum_const,nsmul_eq_mul,h,Nat.cast_succ]
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have wp : 0<w := mul_pos (by linarith) (by positivity)
    have kw : (m:ℝ)+1+1≤k/w := by
      rw [le_div_iff₀ wp,ew]
      linarith only [bw m hm t ht hu,hk]
    have wk : w<k := by
      have b := (le_div_iff₀ wp).mp kw
      nlinarith
    let y := fun i => x i/t
    have hy (i : ℕ) (hi : i∈r) : 0≤y i := div_nonneg (hrx i hi) ht.le
    have ey : ∑ i ∈ r,y i=(↑(m+1:ℕ):ℝ) := by
      unfold y
      rw [← sum_div,div_eq_iff ht.ne',Nat.cast_succ]
      linarith
    have g := ih r y (k/w) hr hy ey (by push_cast; exact kw)
    rw [← sum_erase_add _ _ hj,show (m:ℝ)+1+1=m+2 by ring]
    refine le_trans ?_ (scalar m hm t k w ht.le hu ew (by linarith) wk)
    apply add_le_add
    · have u (i : ℕ) (hi : i∈r) :
          1/(k-∏ l ∈ s.erase i,x l) = (1/(k/w-∏ l ∈ r.erase i,y l))/w := by
        have v : j∈s.erase i := mem_erase.mpr ⟨(mem_erase.mp hi).1.symm,hj⟩
        have eq : (∏ l ∈ s.erase i,x l)=w*(∏ l ∈ r.erase i,y l) := by
          rw [← mul_prod_erase _ _ v,erase_right_comm]
          unfold y
          rw [prod_div_distrib,prod_const,card_erase_of_mem hi,hr,Nat.add_sub_cancel]
          unfold w
          field_simp
          unfold r
          ring
        rw [eq,div_div,sub_mul,div_mul_cancel₀ _ wp.ne',mul_comm w]
      change ∑ i ∈ r,_ ≤ _
      rw [sum_congr rfl u,← sum_div]
      refine (div_le_div_of_nonneg_right g wp.le).trans ?_
      rw [Nat.cast_succ,div_div,sub_mul,div_mul_cancel₀ _ wp.ne',one_mul]
    · have b := avg r y hy (by omega) (by rw [hr]; exact ey)
      unfold y at b
      rw [prod_div_distrib,prod_const,hr,div_le_one (by positivity)] at b
      exact div_le_div_of_nonneg_left zero_le_one (by linarith [pow_le_one₀ ht.le hu (n:=m+1)])
        (sub_le_sub_left b k)
end Note83
end VolOneA

#print axioms VolOneA.Note83.false_three
#print axioms VolOneA.Note83.general
