import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace V34
private theorem cyclicProd {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, -1≤a i) (hb : ∀ i, a i≤1)
    (s : Finset (Fin n)) (p : Equiv.Perm (Fin n)) (fix : ∀ i, i ∉ s → p i=i) :
    1 ≤ ∏ i ∈ s, (1-a i*a (p i)+a (p i)^2) := by
  let F := fun i j => 1-a i*a j+a j^2
  have pos (i j) : 0 ≤ F i j := by
    dsimp [F];nlinarith [ha i,hb i,sq_nonneg (2*a j-a i)]
  have diag (i) : F i i=1 := by dsimp [F]; ring
  change 1 ≤ ∏ i ∈ s, F i (p i)
  induction s using Finset.strongInductionOn generalizing p
  rename_i s ih
  first |
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨m,hm,hmax⟩ := s.exists_max_image a h
    have pm : p m ∈ s := by
      by_contra hn
      have e := p.injective (fix (p m) hn)
      exact hn (e.symm ▸ hm)
    have hs := Finset.erase_ssubset hm
    rw [← Finset.prod_erase_mul _ _ hm]
    by_cases he : p m=m
    · rw [he,diag,mul_one]
      apply ih _ hs p
      intro i hi
      by_cases e : i=m
      · exact e.symm ▸ he
      · exact fix i (fun j => hi (Finset.mem_erase.mpr ⟨e,j⟩))
    let l := p.symm m
    have el : p l=m := p.apply_symm_apply _
    have nl : l≠m := by intro e;rw [e] at el;exact he el
    have hl : l ∈ s := by
      by_contra h
      exact nl ((fix l h).symm.trans el)
    have hl' : l ∈ s.erase m := Finset.mem_erase.mpr ⟨nl,hl⟩
    let q := (Equiv.swap l m).trans p
    have eq (i) (il : i ≠ l) (im : i ≠ m) : q i = p i := by
      dsimp [q]; rw [Equiv.swap_apply_of_ne_of_ne il im]
    have eh : ∀ i, i ∉ s.erase m → q i=i := by
      intro i hi
      by_cases e : i=m
      · subst i; dsimp [q]; rw [Equiv.swap_apply_right,el]
      · have h : i ∉ s := fun g => hi (Finset.mem_erase.mpr ⟨e,g⟩)
        rw [eq i (fun il => h (il.symm ▸ hl)) e,fix i h]
    have step := ih _ hs q eh
    change 1 ≤ ∏ i ∈ s.erase m, F i (q i) at step
    rw [← Finset.prod_erase_mul _ _ hl'] at step ⊢
    have er : (∏ i ∈ (s.erase m).erase l, F i (q i)) = ∏ i ∈ (s.erase m).erase l, F i (p i) := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨il,g⟩ := Finset.mem_erase.mp hi
      rw [eq _ il (Finset.mem_erase.mp g).1]
    have ql : q l=p m := by dsimp [q];rw [Equiv.swap_apply_left]
    rw [er,ql] at step
    rw [el,mul_assoc]
    refine step.trans (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg (fun _ _ => pos _ _)))
    dsimp [F]
    have h0 : 0 ≤ 1-a m*a (p m) := by nlinarith [ha m,hb m,ha (p m),hb (p m),sq_nonneg (a m-a (p m))]
    linarith only [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr (hmax l hl))) (sub_nonneg.mpr (hmax (p m) pm))]

theorem ex412 {n : ℕ} (a : Fin n → ℝ) (p : Equiv.Perm (Fin n))
    (ha : ∀ i, -1≤a i) (hb : ∀ i, a i≤1) :
    1 ≤ ∏ i, (1-a i*a (p i)+a (p i)^2) := cyclicProd a ha hb univ p (by simp)

end V34

#print axioms V34.ex412
