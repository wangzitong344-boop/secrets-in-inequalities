import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 10000000
namespace PartD88

private theorem count (A B C : Finset ℕ) (ha : A.Nonempty) (hb : B.Nonempty)
    (h : ∀ i∈A,∀ j∈B,i+j∈C) : A.card+B.card≤C.card+1 := by
  let a := A.min' ha
  let b := B.max' hb
  have p : a∈A := min'_mem A ha
  have q : b∈B := max'_mem B hb
  let U := B.image (fun j => a+j)
  let V := (A.erase a).image (fun i => i+b)
  have d : Disjoint U V := by
    apply disjoint_left.mpr
    intro n hu hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    obtain ⟨i,hi,e⟩ := mem_image.mp hv
    obtain ⟨r,m⟩ := mem_erase.mp hi
    have l : a ≤ i := min'_le A i m
    have k : j≤b := le_max' B j hj
    omega
  have sub : U∪V⊆C := by
    intro n hn
    rcases mem_union.mp hn with u|v
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp u
      exact h a p j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp v
    exact h i (mem_of_mem_erase hi) b q
  have r := card_le_card sub
  rw [card_union_of_disjoint d] at r
  have e : U.card=B.card := card_image_of_injective B (fun _ _ e => Nat.add_left_cancel e)
  have f : V.card=(A.erase a).card := card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)
  have g := card_erase_add_one p
  omega

noncomputable def tail88 (A : Finset ℕ) (x : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ A,max (x i-t) 0

private theorem jump88 (A : Finset ℕ) (x : ℕ → ℝ) (s t : ℝ) (h : t<s) :
    tail88 A x s+((A.filter fun i => s≤x i).card:ℝ)*(s-t) ≤ tail88 A x t ∧
    ((∀ i∈A,t<x i → s≤x i) → tail88 A x t ≤
      tail88 A x s+((A.filter fun i => s≤x i).card:ℝ)*(s-t)) := by
  have e : ((A.filter fun i => s≤x i).card:ℝ)*(s-t) =
      ∑ i ∈ A,if s≤x i then s-t else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  unfold tail88
  rw [e,← sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro i hi
    split
    · rename_i l
      rw [max_eq_left (by linarith),max_eq_left (by linarith)]
      linarith
    rename_i l
    rw [max_eq_right (by linarith),zero_add]
    exact le_max_right _ _
  · intro p
    apply sum_le_sum
    intro i hi
    split
    · rename_i l
      rw [max_eq_left (by linarith),max_eq_left (by linarith)]
      linarith
    rename_i l
    have k : x i≤t := le_of_not_gt (fun v => l (p i hi v))
    rw [max_eq_right (by linarith),max_eq_right (by linarith),zero_add]

private theorem layer88 (A C : Finset ℕ) (x y z : ℕ → ℝ)
    (px : ∀ i∈A,x i≤1) (py : ∀ i∈A,y i≤1)
    (a b : ℕ) (ha : a∈A) (hb : b∈A) (ea : x a=1) (eb : y b=1)
    (h : ∀ i∈A,∀ j∈A,i+j∈C ∧ min (x i) (y j) ≤ z (i+j))
    (V : Finset ℝ) (t : ℝ) (cover : ∀ i∈A, (t<x i → x i∈V) ∧ (t<y i → y i∈V)) :
    tail88 A x t+tail88 A y t ≤ tail88 C z t+max (1-t) 0 := by
  classical
  induction V using Finset.strongInductionOn generalizing t with
  | _ V ih =>
    rcases le_total 1 t with p|p
    · have aux (u : ℕ → ℝ) (v : ∀ i∈A,u i≤1) : tail88 A u t=0 := by
        exact sum_eq_zero (fun i hi => max_eq_right (by linarith [v i hi]))
      rw [aux x px,aux y py,zero_add]
      exact add_nonneg (sum_nonneg fun i _ => le_max_right _ _) (le_max_right _ _)
    by_cases u : t=1
    · subst t
      have aux (v : ℕ → ℝ) (w : ∀ i∈A,v i≤1) : tail88 A v 1=0 :=
        sum_eq_zero (fun i hi => max_eq_right (by linarith [w i hi]))
      rw [aux x px,aux y py,zero_add]
      exact add_nonneg (sum_nonneg fun i _ => le_max_right _ _) (le_max_right _ _)
    have tt : t<1 := lt_of_le_of_ne p u
    let D := V.filter (fun r => t<r)
    have m : 1∈D := by
      exact mem_filter.mpr ⟨ea ▸ (cover a ha).1 (by linarith),by linarith⟩
    have ne : D.Nonempty := ⟨1,m⟩
    let s := D.min' ne
    have ms : s∈D := min'_mem D ne
    have lp : s≤1 := min'_le D 1 m
    obtain ⟨mv,j⟩ := mem_filter.mp ms
    have fx (i : ℕ) (hi : i∈A) (li : t<x i) : s≤x i :=
      min'_le D _ (mem_filter.mpr ⟨(cover i hi).1 li,li⟩)
    have fy (i : ℕ) (hi : i∈A) (li : t<y i) : s≤y i :=
      min'_le D _ (mem_filter.mpr ⟨(cover i hi).2 li,li⟩)
    have r := ih (V.erase s) (erase_ssubset mv) s (by
      intro i hi
      exact ⟨fun l => mem_erase.mpr ⟨l.ne',(cover i hi).1 (j.trans l)⟩,
        fun l => mem_erase.mpr ⟨l.ne',(cover i hi).2 (j.trans l)⟩⟩)
    have c := count (A.filter (fun i => s≤x i)) (A.filter (fun i => s≤y i))
      (C.filter (fun i => s≤z i)) ⟨a,mem_filter.mpr ⟨ha,by linarith⟩⟩
      ⟨b,mem_filter.mpr ⟨hb,by linarith⟩⟩ (by
        intro i hi j hj
        obtain ⟨hi,li⟩ := mem_filter.mp hi
        obtain ⟨hj,lj⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨(h i hi j hj).1,(le_min li lj).trans (h i hi j hj).2⟩)
    have w := Nat.cast_le (α:=ℝ) |>.mpr c
    push_cast at w
    rw [max_eq_left (sub_nonneg.mpr lp)] at r
    rw [max_eq_left (sub_nonneg.mpr p)]
    linarith only [r,(jump88 A x s t j).2 fx,(jump88 A y s t j).2 fy,
      (jump88 C z s t j).1,mul_le_mul_of_nonneg_right w (sub_nonneg.mpr j.le)]

theorem q88 (n : ℕ) (hn : 0<n) (x y z : ℕ → ℝ) (M : ℝ)
    (hx : ∀ i,0<x i) (hy : ∀ i,0<y i) (hz : ∀ i,0<z i)
    (hM : ∀ i∈range (2*n-1),z i ≤ M)
    (h : ∀ i∈range n,∀ j∈range n,x i*y j ≤ z (i+j)^2) :
    (∑ i ∈ range n,x i)*(∑ i ∈ range n,y i) ≤
      ((M+∑ i ∈ range (2*n-1),z i)/2)^2 := by
  classical
  let A := range n
  let C := range (2*n-1)
  have ne : A.Nonempty := nonempty_range_iff.mpr hn.ne'
  obtain ⟨a,ha,ea⟩ := exists_max_image A x ne
  obtain ⟨b,hb,eb⟩ := exists_max_image A y ne
  have ix (i j : ℕ) (p : i∈A) (q : j∈A) : i+j∈C :=
    mem_range.mpr (by have u := mem_range.mp p; have v := mem_range.mp q; omega)
  let U := √(x a*y b)
  have pa := hx a
  have pb := hy b
  have pu : 0<U := by unfold U; positivity
  have eu : U^2=x a*y b := sq_sqrt (by positivity)
  have hu : U≤M := le_trans (by
    have t := h a ha b hb
    nlinarith [hz (a+b)]) (hM (a+b) (ix a b ha hb))
  let X := fun i => x i/x a
  let Y := fun i => y i/y b
  let Z := fun i => z i/U
  have l := layer88 A C X Y Z
    (fun i hi => (div_le_one pa).mpr (ea i hi)) (fun j hj => (div_le_one pb).mpr (eb j hj))
    a b ha hb (div_self pa.ne') (div_self pb.ne') (by
      intro i hi j hj
      refine ⟨ix i j hi hj,?_⟩
      have g : X i*Y j≤Z (i+j)^2 := by
        unfold X Y Z
        rw [div_pow,eu,div_mul_div_comm]
        exact div_le_div_of_nonneg_right (h i hi j hj) (mul_pos pa pb).le
      have p : 0<X i := div_pos (hx _) pa
      have q : 0<Y j := div_pos (hy _) pb
      have r : 0<Z (i+j) := div_pos (hz _) pu
      rcases le_total (X i) (Y j) with t|t
      · rw [min_eq_left t]; nlinarith
      · rw [min_eq_right t]; nlinarith)
    (A.image X ∪ A.image Y) 0 (by
      intro i hi
      exact ⟨fun _ => mem_union_left _ (mem_image_of_mem X hi),
        fun _ => mem_union_right _ (mem_image_of_mem Y hi)⟩)
  have tail (s : Finset ℕ) (u : ℕ → ℝ) (v : ℝ) (p : ∀ i,0<u i) (q : 0<v) :
      tail88 s (fun i => u i/v) 0=(∑ i ∈ s,u i)/v := by
    rw [sum_div]
    exact sum_congr rfl (fun i _ => by rw [sub_zero,max_eq_left (div_pos (p i) q).le])
  unfold X Y Z at l
  rw [tail A x _ hx pa,tail A y _ hy pb,tail C z _ hz pu,sub_zero,max_eq_left zero_le_one] at l
  let P := ∑ i ∈ A,x i
  let Q := ∑ i ∈ A,y i
  let R := ∑ i ∈ C,z i
  have p : 0<P := sum_pos (fun i _ => hx i) ne
  have q : 0<Q := sum_pos (fun i _ => hy i) ne
  have r : 0≤R := sum_nonneg fun i _ => (hz i).le
  have w : (P/x a+Q/y b)^2 ≤ ((M+R)/U)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact le_trans l (by change R/U+1≤_; rw [div_add_one pu.ne',add_comm R U]
                         exact div_le_div_of_nonneg_right (by linarith) pu.le)
  have k := sq_nonneg (P/x a-Q/y b)
  have d : 4*(P/x a)*(Q/y b)≤((M+R)/U)^2 := by linarith only [w,k]
  rw [div_pow,eu,← mul_div_assoc (4:ℝ) P (x a),div_mul_div_comm,div_le_div_iff_of_pos_right (by positivity)] at d
  change P*Q ≤ ((M+R)/2)^2
  linarith only [d]

end PartD88

#print axioms PartD88.q88
