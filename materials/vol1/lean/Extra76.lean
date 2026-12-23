import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 16000000
open Finset
namespace Extra76

private theorem smooth (S m : ℝ) (hm : 0<m) (hS : m<S) (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ i∈s, 0<a i ∧ a i<S) (e : ∑ i∈s, a i = ∑ _i∈s,m) :
    (∏ _i∈s,(S+m)/(S-m)) ≤ ∏ i∈s,(S+a i)/(S-a i) := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases z : ∀ i∈s, a i=m
    · exact le_of_eq (prod_congr rfl (fun i hi => by rw [z i hi]))
    obtain ⟨i,hi,p⟩ : ∃ i∈s, a i<m := by
      by_contra! h
      exact z (fun i hi => ((sum_eq_sum_iff_of_le h).mp e.symm i hi).symm)
    obtain ⟨j,hj,q⟩ : ∃ j∈s, m<a j := by
      by_contra! h
      exact z ((sum_eq_sum_iff_of_le h).mp e)
    have ji : j∈s.erase i := mem_erase.mpr ⟨by intro u; rw [u] at q; linarith,hj⟩
    let t := (s.erase i).erase j
    let w := a i+a j-m
    let b := fun k => if k=j then w else a k
    have bi : b j=w := if_pos rfl
    have eq (k : ℕ) (hk : k∈t) : b k=a k := if_neg (mem_erase.mp hk).1
    have u := ha i hi
    have v := ha j hj
    have wp : 0<w := by unfold w; linarith [u.1]
    have wl : w<S := by unfold w; linarith [v.2]
    have h := ih (s.erase i) (erase_ssubset hi) b (by
      intro k hk
      by_cases l : k=j
      · rw [l,bi]; exact ⟨wp,wl⟩
      rw [show b k=a k by exact if_neg l]; exact ha k (mem_of_mem_erase hk)) (by
        rw [← add_sum_erase _ _ hi,← add_sum_erase _ _ ji,← add_sum_erase _ (fun _ => m) hi] at e
        rw [← add_sum_erase _ _ ji,bi,sum_congr rfl eq]
        unfold w t
        linarith)
    rw [← mul_prod_erase _ (fun k => (S+b k)/(S-b k)) ji,bi,
      prod_congr rfl (show ∀ k∈t,(S+b k)/(S-b k)=(S+a k)/(S-a k) from fun k hk => by rw [eq k hk])] at h
    have j1 : (S+m)/(S-m)*((S+w)/(S-w)) ≤ (S+a i)/(S-a i)*((S+a j)/(S-a j)) := by
      rw [div_mul_div_comm,div_mul_div_comm,div_le_div_iff₀
        (mul_pos (sub_pos.mpr hS) (sub_pos.mpr wl)) (mul_pos (sub_pos.mpr u.2) (sub_pos.mpr v.2))]
      unfold w
      have sp : 0<S := by linarith
      have pi := u.1
      have pj := v.1
      have l := sub_pos.mpr p
      have r := sub_pos.mpr q
      linarith only [show 0≤S*(a i+a j)*(m-a i)*(a j-m) by positivity]
    have sp : 0<S := by linarith
    rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ (fun k => (S+a k)/(S-a k)) hi,
      ← mul_prod_erase _ (fun k => (S+a k)/(S-a k)) ji]
    refine (mul_le_mul_of_nonneg_left h (div_nonneg (by positivity) (sub_nonneg.mpr hS.le))).trans ?_
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right j1
    apply prod_nonneg
    intro k hk
    have g := ha k (mem_of_mem_erase (mem_of_mem_erase hk))
    exact div_nonneg (add_pos sp g.1).le (sub_nonneg.mpr g.2.le)

private theorem shift (N : ℕ) (f : ℕ → ℝ) (h : ∀ i, f (i+N)=f i) (k : ℕ) (pos : ∀ i,0<f i) :
    (∏ i∈range N,f (k+i)) = ∏ i∈range N,f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have j := prod_range_succ' (fun i => f (k+i)) N
    rw [prod_range_succ,ih,h,Nat.add_zero] at j
    have p := (pos k).ne'
    simp only [show ∀ i, k.succ+i=k+(i+1) by intro i; omega]
    exact mul_right_cancel₀ p j.symm


noncomputable def W (a : ℕ → ℝ) (n i : ℕ) := ∑ j∈range n,a (i+j)

theorem general (n : ℕ) (hn : 0<n) (a : ℕ → ℝ) (ha : ∀ i, 0<a i)
    (per : ∀ i, a (i+(2*n+1))=a i) :
    (∏ i∈range (2*n+1), W a n i/(n:ℝ)) ≤
      ∏ i∈range (2*n+1), W a (n+1) i/((n:ℝ)+1) := by
  let N := 2*n+1
  let S := ∑ i∈range N,a i
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have add (i u v : ℕ) : W a (u+v) i=W a u i+W a v (u+i) := by
    unfold W
    rw [sum_range_add]
    simp only [Nat.add_assoc,show ∀ j, u+(i+j)=i+(u+j) by intro j; omega]
  have full (i : ℕ) : W a N i=S := by
    induction i with
    | zero => simp [W,S]
    | succ i ih =>
      have j := sum_range_succ' (fun k => a (i+k)) N
      rw [sum_range_succ,show a (i+N)=a i from per i,Nat.add_zero] at j
      unfold W at *
      simp only [show ∀ k, i.succ+k=i+(k+1) by intro k; omega]
      exact (add_right_cancel j.symm).trans ih
  have pp (u i : ℕ) (hu : 0<u) : 0<W a u i :=
    sum_pos (fun j _ => ha _) (nonempty_range_iff.mpr hu.ne')
  have pe (u i : ℕ) : W a u (i+N)=W a u i := by
    apply sum_congr rfl
    intro j _
    rw [show i+N+j=i+j+N by omega,per]
  let p := W a n
  let q := W a (n+1)
  have l (i : ℕ) : p i+q (n+i)=S := by
    rw [← full i,show N=n+(n+1) by omega,add]
  have eq (i : ℕ) : p i+p (n+i)+a (2*n+i)=S := by
    have h := l i
    unfold q W at h
    rw [sum_range_succ,show n+i+n=2*n+i by omega] at h
    exact (add_assoc _ _ _).trans h
  have pos (i : ℕ) : 0<p i := pp _ i hn
  have qp (i : ℕ) : 0<q i := pp _ i (by omega)
  have sp : 0<S := by linarith [l 0,pos 0,qp (n+0)]
  have al (i : ℕ) : a i<S := by
    have j := eq (i+1)
    rw [show 2*n+(i+1)=i+(2*n+1) by omega,per] at j
    linarith [pos (i+1),pos (n+(i+1))]
  let m := S/(N:ℝ)
  have mp : 0<m := by unfold m N; positivity
  have ml : m<S := by
    unfold m
    rw [div_lt_iff₀ (by unfold N; positivity)]
    unfold N
    push_cast
    nlinarith
  have h := smooth S m mp ml (range N) a (fun i _ => ⟨ha i,al i⟩) (by
    rw [sum_const,card_range,nsmul_eq_mul]
    exact (mul_div_cancel₀ S (by unfold N; positivity : (N:ℝ)≠0)).symm)
  have me : (S+m)/(S-m)=((n:ℝ)+1)/n := by
    rw [div_eq_div_iff (sub_pos.mpr ml).ne' np.ne']
    unfold m N
    push_cast
    field_simp
    ring
  rw [me,prod_const,card_range] at h
  let R := fun i => (S+a i)/(S-a i)
  let U := fun i => (S-p i)/p i
  have rp (i : ℕ) : 0<R i := div_pos (add_pos sp (ha i)) (sub_pos.mpr (al i))
  have up (i : ℕ) : 0<U i := div_pos (by linarith [l i,qp (n+i)]) (pos i)
  have cmp (i : ℕ) : R (2*n+i)^2 ≤ U i*U (n+i) := by
    unfold R U
    rw [div_pow,div_mul_div_comm,div_le_div_iff₀ (pow_pos (sub_pos.mpr (al _)) 2)
      (mul_pos (pos i) (pos _)),← eq i]
    linarith only [mul_nonneg (mul_pos sp (ha (2*n+i))).le (sq_nonneg (p i-p (n+i))),
      congrArg (fun v => v*a (2*n+i)*(p i-p (n+i))^2) (eq i)]
  have j := prod_le_prod (s:=range N) (fun i _ => sq_nonneg (R (2*n+i))) (fun i _ => cmp i)
  rw [prod_pow,prod_mul_distrib,shift N R (by intro i; unfold R; rw [show a (i+N)=a i from per i]) _ rp,
    shift N U (by intro i; unfold U p; rw [pe]) _ up,← sq] at j
  have cmp' : (∏ i∈range N,R i) ≤ ∏ i∈range N,U i := by
    have h1 := prod_pos (s:=range N) (fun i _ => rp i)
    have h2 := prod_pos (s:=range N) (fun i _ => up i)
    nlinarith
  have z := h.trans cmp'
  unfold U at z
  rw [div_pow,prod_div_distrib,div_le_div_iff₀ (by positivity) (prod_pos (fun i _ => pos i)),
    prod_congr rfl (show ∀ i∈range N,S-p i=q (n+i) from fun i _ => by linarith [l i]),
    shift N q (pe _) n qp] at z
  rw [prod_div_distrib,prod_div_distrib,prod_const,prod_const,card_range,
    div_le_div_iff₀ (by positivity) (by positivity),mul_comm (∏ i∈range (2*n+1),W a n i)]
  exact z
end Extra76

#print axioms Extra76.general
