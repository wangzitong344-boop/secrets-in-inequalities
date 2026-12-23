import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 1200
namespace V34
private lemma join414 (x y z t : ℝ) (h1 : x≥y) (h2 : y≥z) (h3 : z≥t) (h4 : 0≤t) :
    (x^2+y^2)*(z^2+t^2) ≤ 2*(x^2+t^2)*y*z := by
  have xy : y^2≤x^2 := by nlinarith
  have zt : t^2≤z^2 := by nlinarith
  have w : 0≤(x^2-y^2)*(2*y*z-z^2-t^2) :=
    mul_nonneg (sub_nonneg.mpr xy) (by nlinarith)
  have v : 0≤(y^2-y*z)*(z^2-t^2) :=
    mul_nonneg (by nlinarith) (sub_nonneg.mpr zt)
  linarith only [w,v,mul_nonneg (show 0≤2*y*z by nlinarith) (sq_nonneg (y-z))]

private noncomputable def pairs414 (a : ℕ → ℝ) (m : ℕ) :=
  ∏ i ∈ range m, ((a (2*i))^2+(a (2*i+1))^2)

private lemma compress414 (a : ℕ → ℝ) (ha : ∀ i,0≤a i) (ho : Antitone a) (m : ℕ) :
    pairs414 a (m+1) ≤ 2^m*((a 0)^2+(a (2*m+1))^2)*(∏ j ∈ range (2*m),a (j+1)) := by
  induction m with
  | zero => simp [pairs414]
  | succ m ih =>
    let x := a 0
    let y := a (2*m+1)
    let z := a (2*m+2)
    let t := a (2*m+3)
    let P := ∏ j ∈ range (2*m),a (j+1)
    have q : (x^2+y^2)*(z^2+t^2) ≤ 2*(x^2+t^2)*y*z :=
      join414 _ _ _ _ (ho (by omega)) (ho (by omega)) (ho (by omega)) (ha _)
    have p0 : 0≤P := prod_nonneg (fun _ _ => ha _)
    have l := mul_le_mul_of_nonneg_right ih (show 0≤z^2+t^2 by positivity)
    change pairs414 a (m+1)*(z^2+t^2) ≤ 2^m*(x^2+y^2)*P*(z^2+t^2) at l
    have k : pairs414 a (m+1+1)=pairs414 a (m+1)*(z^2+t^2) := by
      unfold pairs414
      rw [prod_range_succ,show 2*(m+1)=2*m+2 by omega]
    rw [k,show 2*(m+1)=2*m+2 by omega,prod_range_succ,prod_range_succ,pow_succ]
    change pairs414 a (m+1)*(z^2+t^2) ≤ 2^m*2*(x^2+t^2)*(P*y*z)
    linarith only [l,mul_le_mul_of_nonneg_left q (show 0≤2^m*P by positivity)]

private lemma edge414 (b x y c : ℝ) (h1 : b≥x) (h2 : x≥y) (h3 : y≥c) (h4 : 0≤c) :
    b*c*(x^2+y^2) ≤ 2*((b+x+y+c)/4)^4 := by
  let p := (b+x)/2
  let q := (y+c)/2
  have y0 : 0≤y := by linarith
  have x0 : 0≤x := by linarith
  have b0 : 0≤b := by linarith
  have q0 : 0≤q := by dsimp [q];linarith
  have p0 : 0≤p := by dsimp [p];linarith
  have px : x≤p := by dsimp [p];linarith
  have qy : q≤y := by dsimp [q];linarith
  have pb : b*x≤p^2 := by dsimp [p];nlinarith [sq_nonneg (b-x)]
  have qc : c*y≤q^2 := by dsimp [q];nlinarith [sq_nonneg (y-c)]
  rcases q0.eq_or_lt with hq|hq
  · have z : c=0 := by dsimp [q] at hq;linarith
    rw [z,mul_zero,zero_mul]
    positivity
  have pp : 0<p := by linarith
  have h : 0≤(p*y-x*q)*(p*x-q*y) := by
    apply mul_nonneg <;> nlinarith
  have w : b*c*(x^2+y^2)≤ p*q*(p^2+q^2) := by
    apply le_of_mul_le_mul_left _ (show 0<p*q by positivity)
    linarith only [mul_nonneg h (show 0≤b*c by positivity),
      mul_le_mul_of_nonneg_right (mul_le_mul pb qc (by positivity) (by positivity))
      (show 0≤p^2+q^2 by positivity)]
  have z : (b+x+y+c)/4=(p+q)/2 := by dsimp [p,q];ring
  rw [z]
  linarith only [w,sq_nonneg ((p-q)^2)]

private lemma prod414 (a : ℕ → ℝ) (ha : ∀ i,0≤a i)
    (s : ℝ) (hs : 0<s) (m : ℕ) :
    (∏ i ∈ range m,a i) ≤ s^m * Real.exp ((∑ i ∈ range m,a i)/s-m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have q : a m ≤ s*Real.exp (a m/s-1) := by
      have w := Real.add_one_le_exp (a m/s-1)
      rw [sub_add_cancel,div_le_iff₀ hs,mul_comm] at w
      exact w
    have l := mul_le_mul ih q (ha m) (by positivity)
    rw [prod_range_succ,sum_range_succ,Nat.cast_succ,pow_succ,
      show ((∑ i ∈ range m,a i)+a m)/s-((m:ℝ)+1)=((∑ i ∈ range m,a i)/s-m)+(a m/s-1) by ring,
      Real.exp_add]
    linarith only [l]

private lemma middle414 (a : ℕ → ℝ) (ha : ∀ i,0≤a i) (ho : Antitone a) (m : ℕ)
    (s b c : ℝ) (hs : 0<s) (hb : a 0≤b) (hc : c≤a (2*m-1)) (cp : 0≤c)
    (h : b+c+(∑ j ∈ range (2*m),a j)=(2*m+2:ℝ)*s) :
    b*c*pairs414 a m ≤ 2^m*s^(2*m+2) := by
  cases m with
  | zero =>
    simp at h
    simp [pairs414]
    nlinarith [sq_nonneg (b-c),congrArg (fun x : ℝ => x^2) h]
  | succ m =>
    have bp := (ha 0).trans hb
    rw [show 2*(m+1)-1=2*m+1 by omega] at hc
    let r := (b+a 0+a (2*m+1)+c)/4
    have r0 : 0≤r := by
      dsimp [r];have := ha 0;have := ha (2*m+1);positivity
    have edge : b*c*((a 0)^2+(a (2*m+1))^2) ≤ 2*r^4 :=
      edge414 _ _ _ _ hb (ho (by omega)) hc cp
    have w : r^4 ≤ s^4*Real.exp (4*(r/s-1)) := by
      have z := Real.add_one_le_exp (r/s-1)
      rw [sub_add_cancel,div_le_iff₀ hs,mul_comm] at z
      have q := pow_le_pow_left₀ r0 z 4
      rw [mul_pow,← Real.exp_nat_mul] at q
      norm_num at q
      exact q
    let P := ∏ j ∈ range (2*m),a (j+1)
    let B := ∑ j ∈ range (2*m),a (j+1)
    have p0 : 0≤P := prod_nonneg (fun _ _ => ha _)
    have hh : B+4*r=(2*(m:ℝ)+4)*s := by
      rw [show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ',Nat.cast_succ] at h
      dsimp [B,r]
      linarith only [h]
    have ps : r^4*P ≤ s^(2*(m+1)+2) := by
      have z := prod414 (fun i => a (i+1)) (fun i => ha _) s hs (2*m)
      change P ≤ s^(2*m)*Real.exp (B/s-↑(2*m:ℕ)) at z
      have q := mul_le_mul w z p0 (by positivity)
      have id : 4*(r/s-1)+(B/s-↑(2*m:ℕ))=0 := by
        rw [Nat.cast_mul,Nat.cast_ofNat]
        field_simp
        linarith only [hh]
      apply le_trans q
      rw [mul_mul_mul_comm,← Real.exp_add,id,Real.exp_zero,mul_one,← pow_add,
        show 4+2*m=2*(m+1)+2 by omega]
    have z := mul_le_mul_of_nonneg_left (compress414 a ha ho m) (show 0≤b*c by positivity)
    change b*c*pairs414 a (m+1) ≤ b*c*(2^m*((a 0)^2+(a (2*m+1))^2)*P) at z
    rw [pow_succ (2:ℝ) m]
    linarith only [z,mul_le_mul_of_nonneg_right edge (show 0≤2^m*P by positivity),
      mul_le_mul_of_nonneg_left ps (show 0≤(2:ℝ)^m by positivity)]

private lemma cubic414 (n : ℕ) (u : ℝ) (hu : 0≤u) :
    1+n*u+n*(n-1)*u^2/2+n*(n-1)*(n-2)*u^3/6 ≤ (1+u)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ (1+u) n]
    have q : 0≤(n:ℝ)*(n-1)*(n-2) := by
      by_cases h : n≤1
      · rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;> norm_num
      have hn : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    linarith only [mul_le_mul_of_nonneg_right ih (show 0≤1+u by positivity),
      mul_nonneg q (show 0≤u^4 by positivity)]

private lemma scalar414 (n : ℕ) (hn : 4≤n) (p q : ℝ) (hp : 0≤p) (hq : 0≤q) (hq1 : q≤1) :
    ((1+p)^2+1)*(1+q^2) ≤ 2*(1+(p+q)/((n:ℝ)-1))^n := by
  have nn : (4:ℝ)≤n := by exact_mod_cast hn
  have nm : (0:ℝ)<n-1 := by linarith
  let u := (p+q)/((n:ℝ)-1)
  have e : p+q=((n:ℝ)-1)*u := by dsimp [u];field_simp
  have up : 0≤u := by dsimp [u];positivity
  have z : 1+(p+q)+(p+q)^2/2+(p+q)^3/8 ≤ (1+u)^n := by
    rw [e]
    have q1 : 0≤(n:ℝ)-1 := nm.le
    have q2 : 0≤(n:ℝ)^2-2*n-3 := by nlinarith
    linarith only [cubic414 n u up,up,mul_nonneg q1 (sq_nonneg u),
      mul_nonneg (mul_nonneg q1 q2) (show 0≤u^3 by positivity)]
  have s : 4*p^2*q^2≤(p+q)^3 := by
    have w := mul_nonneg (sq_nonneg (p-q)) (show 0≤p+q by positivity)
    linarith only [w,mul_le_mul_of_nonneg_left hq1 (show 0≤p^2*q by positivity),
      show 0≤p*q^2 by positivity]
  change _≤2*(1+u)^n
  linarith only [z,s,mul_le_mul_of_nonneg_left hq1 (show 0≤p*q by positivity),
    mul_le_mul_of_nonneg_left hq1 hq,hq]

private lemma final414 (m : ℕ) (x b s c z P : ℝ) (hs : 0<s)
    (h1 : b≤x) (h2 : s≤b) (h3 : c≤s) (h4 : z≤c) (h5 : 0≤z) (hP : 0≤P)
    (hp : b*c*P ≤ 2^m*s^(2*m+2)) (h : x+(2*m+2)*s+z=2*m+3) :
    (x^2+b^2)*P*(c^2+z^2) ≤ 2^(m+1) := by
  have bp : 0≤b := by linarith
  have cp : 0≤c := by linarith
  have l : s*(x^2+b^2) ≤ b*(x^2+s^2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h2) (show 0≤x^2-b*s by nlinarith)]
  have r : s*(c^2+z^2) ≤ c*(s^2+z^2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h3) (show 0≤c*s-z^2 by nlinarith)]
  have bound : (x^2+b^2)*P*(c^2+z^2)≤2^m*s^(2*m)*(x^2+s^2)*(s^2+z^2) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
    rw [pow_add] at hp
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul l r (by positivity) (by positivity)) hP,
      mul_le_mul_of_nonneg_right hp (show 0≤(x^2+s^2)*(s^2+z^2) by positivity)]
  let p := x/s-1
  let q := z/s
  have pp : 0≤p := sub_nonneg.mpr ((le_div_iff₀ hs).mpr (by linarith))
  have qp : 0≤q := div_nonneg h5 hs.le
  have q1 : q≤1 := (div_le_iff₀ hs).mpr (by linarith)
  have x1 : x=s*(1+p) := by dsimp [p]; rw [add_sub_cancel,mul_div_cancel₀ _ hs.ne']
  have z1 : z=s*q := (mul_div_cancel₀ _ hs.ne').symm
  let n := 2*m+4
  have hn : 4≤n := by dsimp [n];omega
  have n1 : (n:ℝ)-1=2*m+3 := by dsimp [n];push_cast;ring
  have hq : s*(1+(p+q)/((n:ℝ)-1))=1 := by
    rw [n1]
    field_simp
    linarith only [h,x1,z1]
  have fin := mul_le_mul_of_nonneg_left (scalar414 n hn p q pp qp q1)
    (show 0≤s^n by positivity)
  rw [mul_left_comm (s^n) 2,← mul_pow,hq,one_pow,mul_one] at fin
  dsimp [n] at fin
  rw [pow_add] at fin
  apply le_trans bound
  rw [x1,z1,pow_succ (2:ℝ) m]
  linarith only [mul_le_mul_of_nonneg_left fin (show 0≤(2:ℝ)^m by positivity)]

private lemma full414 (a : ℕ → ℝ) (ha : ∀ i,0≤a i) (ho : Antitone a) (m : ℕ)
    (h : ∑ j ∈ range (2*m+4),a j=2*(m:ℝ)+3) :
    pairs414 a (m+2) ≤ 2^(m+1) := by
  let v := fun i => a (i+2)
  let b := a 1
  let c := a (2*m+2)
  let z := a (2*m+3)
  let P := pairs414 v m
  have vp (i) : 0≤v i := ha _
  have vo : Antitone v := fun i j hij => ho (Nat.add_le_add_right hij 2)
  have bc : c≤b := ho (by omega)
  have cz : z≤c := ho (by omega)
  have bx : b≤a 0 := ho (by omega)
  have bz : 0≤z := ha _
  have cp : 0≤c := ha _
  have pr : 0≤P := prod_nonneg (fun _ _ => by positivity)
  have id : pairs414 a (m+2)=((a 0)^2+b^2)*P*(c^2+z^2) := by
    unfold pairs414
    rw [prod_range_succ,prod_range_succ']
    have k : (∏ i ∈ range m,((a (2*(i+1)))^2+(a (2*(i+1)+1))^2))=P := by
      apply prod_congr rfl
      intro i _
      dsimp [v]
      rw [show 2*(i+1)=2*i+2 by omega, show 2*i+2+1=2*i+1+2 by omega]
    rw [k,show 2*(m+1)=2*m+2 by omega]
    dsimp [b,c,z]
    ring
  rw [id]
  have sum : a 0+(b+c+(∑ j ∈ range (2*m),v j))+z=2*(m:ℝ)+3 := by
    rw [sum_range_succ,sum_range_succ,sum_range_succ',sum_range_succ'] at h
    dsimp [v,b,c,z]
    linarith only [h]
  let s := (b+c+(∑ j ∈ range (2*m),v j))/(2*(m:ℝ)+2)
  have se : b+c+(∑ j ∈ range (2*m),v j)=(2*(m:ℝ)+2)*s :=
    (mul_div_cancel₀ _ (by positivity)).symm
  have sb : s≤b := by
    have q := Finset.sum_le_sum (s:=range (2*m))
      (fun j _ => show v j≤b from ho (by omega))
    rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_mul,Nat.cast_ofNat] at q
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [q,bc])
  have sc : c≤s := by
    have q := Finset.sum_le_sum (s:=range (2*m))
      (fun j hj => show c≤v j from ho (by have := mem_range.mp hj;omega))
    rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_mul,Nat.cast_ofNat] at q
    exact (le_div_iff₀ (by positivity)).mpr (by linarith only [q,bc])
  rcases (cp.trans sc).eq_or_lt with s0|sp
  · have c0 : c=0 := by linarith
    have z0 : z=0 := by linarith
    rw [c0,z0];simp
  have mid := middle414 v vp vo m s b c sp (ho (by omega))
    (ho (by omega)) cp se
  exact final414 m (a 0) b s c z P sp bx sb sc cz bz pr mid (by linarith only [sum,se])

theorem prac414 (n : ℕ) (hn : 1≤n) (a : ℕ → ℝ)
    (ha : ∀ i, i<2*n → 0≤a i) (ho : ∀ i j, i≤j → j<2*n → a j≤a i)
    (h : ∑ i ∈ range (2*n),a i=2*(n:ℝ)-1) :
    (∏ i ∈ range n,((a (2*i))^2+(a (2*i+1))^2)) ≤ 2^(n-1) := by
  let b := fun i => if i<2*n then a i else 0
  have bp (i) : 0≤b i := by
    dsimp [b]
    split
    · exact ha _ (by assumption)
    · exact le_rfl
  have bo : Antitone b := by
    intro i j ij
    by_cases hj : j<2*n
    · simp only [b,if_pos hj,if_pos (lt_of_le_of_lt ij hj)]
      exact ho i j ij hj
    · rw [show b j=0 from if_neg hj];exact bp i
  have eq : (∏ i ∈ range n,((a (2*i))^2+(a (2*i+1))^2))=pairs414 b n := by
    apply prod_congr rfl
    intro i hi
    have z := mem_range.mp hi
    simp only [b,if_pos (show 2*i<2*n by omega),if_pos (show 2*i+1<2*n by omega)]
  rw [eq]
  have sum : ∑ i ∈ range (2*n),b i=2*(n:ℝ)-1 :=
    (sum_congr rfl (fun i hi => show b i=a i from if_pos (mem_range.mp hi))).trans h
  match n with
  | 0 => omega
  | 1 =>
    norm_num [sum_range_succ] at sum
    norm_num [pairs414,prod_range_succ]
    nlinarith [mul_nonneg (bp 0) (bp 1)]
  | m+2 =>
    rw [show 2*(m+2)=2*m+4 by omega] at sum
    push_cast at sum
    exact full414 b bp bo m (by linarith only [sum])

end V34

#print axioms V34.prac414
