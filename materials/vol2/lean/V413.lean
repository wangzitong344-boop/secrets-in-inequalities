import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Real Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000
namespace V413
noncomputable section

variable {n : ℕ}
def edit (x : Fin n → ℝ) (i j : Fin n) (a b : ℝ) :=
  fun k => if k=i then a else if k=j then b else x k

def R (i j : Fin n) : Finset (Fin n) := (univ.erase i).erase j

private theorem sumPair (x : Fin n → ℝ) {i j : Fin n} (h : i ≠ j)
    (g : ℝ → ℝ) : ∑ k, g (x k) = g (x i)+g (x j)+∑ k ∈ R i j, g (x k) := by
  have hi : i ∈ (univ : Finset (Fin n)) := mem_univ i
  have hj : j ∈ univ.erase i := by simp [h.symm]
  rw [← add_sum_erase _ (fun k => g (x k)) hi, ← add_sum_erase _ (fun k => g (x k)) hj]
  dsimp [R]; ring

private theorem prodPair (x : Fin n → ℝ) {i j : Fin n} (h : i ≠ j)
    (g : ℝ → ℝ) : ∏ k, g (x k) = g (x i)*g (x j)*∏ k ∈ R i j, g (x k) := by
  have hi : i ∈ (univ : Finset (Fin n)) := mem_univ i
  have hj : j ∈ univ.erase i := by simp [h.symm]
  rw [← mul_prod_erase _ (fun k => g (x k)) hi, ← mul_prod_erase _ (fun k => g (x k)) hj]
  dsimp [R]; ring

private theorem sumEdit (x : Fin n → ℝ) {i j : Fin n} (h : i ≠ j)
    (g : ℝ → ℝ) (a b : ℝ) :
    ∑ k, g (edit x i j a b k) = g a+g b+∑ k ∈ R i j, g (x k) := by
  rw [sumPair _ h g]
  have h1 : edit x i j a b i = a := by simp [edit]
  have h2 : edit x i j a b j = b := by simp [edit,h.symm]
  rw [h1,h2]
  congr 1
  apply sum_congr rfl
  intro k hk
  simp [edit,(mem_erase.mp hk).1,(mem_erase.mp (mem_erase.mp hk).2).1]

private theorem prodEdit (x : Fin n → ℝ) {i j : Fin n} (h : i ≠ j)
    (g : ℝ → ℝ) (a b : ℝ) :
    ∏ k, g (edit x i j a b k) = g a*g b*∏ k ∈ R i j, g (x k) := by
  rw [prodPair _ h g]
  have h1 : edit x i j a b i = a := by simp [edit]
  have h2 : edit x i j a b j = b := by simp [edit,h.symm]
  rw [h1,h2]
  congr 1
  apply prod_congr rfl
  intro k hk
  simp [edit,(mem_erase.mp hk).1,(mem_erase.mp (mem_erase.mp hk).2).1]

private theorem shift (a b S K : ℝ) (hb : 0<b) (h : b<a) (hs : 0<S) (hk : K*(a*b)<S^2) :
    ∃ u v : ℝ, b≤u ∧ u≤a ∧ b≤v ∧ v≤a ∧ u*v=a*b ∧ u+v<a+b ∧ K*(a*b)<S*(S+(u+v)-(a+b)) := by
  obtain ⟨e,he,hl⟩ := exists_between (lt_min (sub_pos.mpr h)
    (div_pos (sub_pos.mpr hk) hs))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hl
  let u := a-e
  let v := a*b/u
  have hu : b<u := by dsimp [u];linarith
  have hu1 : u<a := by dsimp [u];linarith
  have pu := hb.trans hu
  have eq : u*v=a*b := mul_div_cancel₀ _ pu.ne'
  have hv : b<v := (lt_div_iff₀ pu).mpr (by nlinarith)
  have hv1 : v≤a := (div_le_iff₀ pu).mpr (by nlinarith)
  refine ⟨u,v,hu.le,hu1.le,hv.le,hv1,eq,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ pu.le
    linarith only [eq,mul_pos (sub_pos.mpr hu1) (sub_pos.mpr hu)]
  have t := (lt_div_iff₀ hs).mp h2
  have w : u+e=a := by unfold u;ring
  linarith only [t,mul_pos hs (sub_pos.mpr hv),show S*(u+e)=S*a by rw [w]]
private theorem crit (n a b U B : ℝ) (hn : 3≤n) (hb : 0<b) (ha : b<a)
    (u0 : 1+a+(n-1)*b≤U) (hU : n+1≤U) (he : B=(1+n*a)*(1+n*b))
    (rest : a*b≤1 → n-1+a+b≤U) (bad : B<(n^2*(a*b)-1)*U) :
    B^2 < n*(n^2*(a*b)-1)*U^2 := by
  have pn : 0<n := by linarith
  have pa := hb.trans ha
  have pu : 0<U := by linarith
  have pb : 0<B := by rw [he];positivity
  by_cases e : B<n*U
  · linarith only [mul_pos (sub_pos.mpr bad) (show 0<n*U by positivity),
      mul_pos (sub_pos.mpr e) pb]
  have nb := le_of_not_gt e
  rcases le_total (a*b) 1 with h|h
  · have c : B-n*U < n^2*(a*b)-1-n := by
      linarith only [mul_le_mul_of_nonneg_left (rest h) pn.le,he,
        show 0<n^2-2*n-2 by nlinarith]
    have w : B+n*U ≤ n*U^2 := by
      linarith only [he,mul_le_mul_of_nonneg_left (rest h) pn.le,
        mul_le_mul_of_nonneg_left h (sq_nonneg n),
        mul_le_mul_of_nonneg_left (show 3≤U^2-2*U by nlinarith) pn.le,hn]
    linarith only [mul_le_mul_of_nonneg_left w (sub_nonneg.mpr nb),
      mul_lt_mul_of_pos_right c (show 0<n*U^2 by positivity)]
  let t := √((n^2*(a*b)-1)/n)
  have eq : t^2=(n^2*(a*b)-1)/n := Real.sq_sqrt (div_nonneg (by nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg n)]) pn.le)
  have l : n*t^2=n^2*(a*b)-1 := by rw [eq,mul_div_cancel₀ _ pn.ne']
  have ht : 3/2≤t := by
    have tp : 0≤t := Real.sqrt_nonneg _
    have v : 9/4≤t^2 := by
      rw [eq];apply (le_div_iff₀ pn).mpr
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg n)]
    nlinarith
  have q : 0 < 3*n^2*t^2-2*n^2*t-n^2-4*n*t^2+4*n-4 := by
    have s (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
        0 < 3*(3+x)^2*(3/2+y)^2-2*(3+x)^2*(3/2+y)-(3+x)^2-4*(3+x)*(3/2+y)^2+4*(3+x)-4 := by
      ring_nf; positivity
    simpa using s (n-3) (t-3/2) (by linarith) (by linarith)
  let X := n*(t-1)*a
  let Y := n*((n-1)*t-1)*b
  have v : (n*t^2-n*t+2)^2 < (X+Y)^2 := by
    have r : n^2*(a*b)=n*t^2+1 := by linarith
    have pt : 0<t := by linarith
    have z := mul_pos (sq_pos_of_pos pt) q
    have w : 4*X*Y=4*(t-1)*((n-1)*t-1)*(n*t^2+1) := by
      rw [←r];unfold X Y;ring
    linarith only [w,z,sq_nonneg (X-Y)]
  have w : n*t^2-n*t+2<X+Y := by
    have i : 0<t-1 := by linarith
    have j : 0<(n-1)*t-1 := by nlinarith
    have x : 0<X := by unfold X;positivity
    have y : 0<Y := by unfold Y;positivity
    by_contra! f
    exact (not_le_of_gt v) (pow_le_pow_left₀ (by positivity) f 2)
  have pt : 0<t := by linarith
  have bnd : B < n*t*U := by
    unfold X Y at w
    linarith only [w,l,he,mul_le_mul_of_nonneg_left u0 (show 0≤n*t by positivity)]
  linarith only [pow_lt_pow_left₀ bnd pb.le (show (2:ℕ)≠0 by decide),
    show n*U^2*(n*t^2)=n*U^2*(n^2*(a*b)-1) by rw [l]]
private theorem am (s : Finset (Fin n)) (h : 0 < s.card) (x : Fin n → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∏ i ∈ s, x i ≤ ((∑ i ∈ s, x i) / s.card)^s.card := by
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast h
  have ht := Real.geom_mean_le_arith_mean s (fun _ => 1) x (by intros; norm_num) (by simpa using hp) hx
  simp only [Real.rpow_one,one_mul,sum_const,nsmul_eq_mul,mul_one] at ht
  have hk := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg hx) _) ht s.card
  rwa [Real.rpow_inv_natCast_pow (prod_nonneg hx) h.ne'] at hk


private theorem ge1 (s : Finset (Fin n)) (hp : 0<s.card) (y : Fin n→ℝ) (hy : ∀ i,0<y i)
    (h : 1 ≤ ∏ i∈s,y i) : (s.card:ℝ)≤∑ i∈s,y i := by
  have g := am s hp y (fun i _ => (hy i).le)
  have hn : (0:ℝ)<s.card := by exact_mod_cast hp
  by_contra! f
  have u : (∑ i∈s,y i)/s.card < 1 := (div_lt_one hn).mpr f
  have v := pow_lt_pow_left₀ u (div_nonneg (sum_nonneg (fun i _=>(hy i).le)) hn.le) hp.ne'
  rw [one_pow] at v
  linarith only [v,h,g]
private theorem pair (n x y p B : ℝ) (hn : 0<n) (hx : 0<x) (hy : 0<y)
    (hp : x*y=p) (hb : B=(1+n*x)*(1+n*y)) :
    1/(1+n*x)+1/(1+n*y)=1-(n^2*p-1)/B := by
  rw [hb,←hp];field_simp;ring
theorem q413 (hn : 3≤n) (x : Fin n → ℝ) (hx : ∀ i,0<x i) (hp : ∏ i,x i=1) :
    1 ≤ (∑ i,1/(1+n*x i))+1/(1+∑ i,x i) := by
  have hn' : 0<n := by omega
  have pn : (0:ℝ)<n := by exact_mod_cast hn'
  have e : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn'⟩,mem_univ _⟩
  obtain ⟨r,_,hr⟩ := univ.exists_min_image x e
  obtain ⟨t,_,ht⟩ := univ.exists_max_image x e
  let T := Set.Icc (fun _ : Fin n => x r) (fun _ => x t) ∩ {y : Fin n → ℝ | ∏ i,y i=1}
  have cm : IsCompact T := isCompact_Icc.inter_right
    (isClosed_eq (continuous_finset_prod _ (fun i _=>continuous_apply i)) continuous_const)
  have mem : x ∈ T := ⟨⟨fun i=>hr i (mem_univ _),fun i=>ht i (mem_univ _)⟩,hp⟩
  have pos (y : Fin n→ℝ) (hy : y∈T) (i : Fin n) : 0<y i := (hx r).trans_le (hy.1.1 i)

  let F := fun y : Fin n→ℝ => (∑ i,1/(1+n*y i))+1/(1+∑ i,y i)
  have cF : ContinuousOn F T := by
    apply ContinuousOn.add
    · apply continuousOn_finset_sum
      intro i _
      apply continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul (continuous_apply i).continuousOn))
      intro y hy
      have p := pos y hy i
      positivity
    apply continuousOn_const.div (continuousOn_const.add
      (continuous_finset_sum _ (fun i _=>continuous_apply i)).continuousOn)
    intro y hy
    have p := sum_pos (s:=univ) (fun i _=>pos y hy i) e
    positivity
  by_contra! bad
  obtain ⟨y,hy,hm⟩ := cm.exists_isMinOn ⟨x,mem⟩ cF
  have sm : F y < 1 := lt_of_le_of_lt (hm mem) bad
  obtain ⟨i,_,hi⟩ := univ.exists_max_image y e
  obtain ⟨j,_,hj⟩ := univ.exists_min_image y e
  have ha := pos y hy i
  have hb := pos y hy j
  have py : ∏ i,y i=1 := hy.2
  by_cases eq : y i≤y j
  · have ey : ∀ k,y k=y i := fun k => le_antisymm (hi k (mem_univ _)) (eq.trans (hj k (mem_univ _)))
    have u : y i^n=1 := by simpa [ey] using py
    have h1 : y i=1 := by
      rcases lt_trichotomy (y i) 1 with h|h|h
      · have g := pow_lt_pow_left₀ h ha.le hn'.ne'
        rw [one_pow,u] at g;linarith
      · exact h
      have g := pow_lt_pow_left₀ h zero_le_one hn'.ne'
      rw [one_pow,u] at g;linarith
    have w : ∀ k,y k=1 := fun k => (ey k).trans h1

    have v : F y=1 := by
      simp [F,w]
      field_simp
      <;> ring
    linarith
  have l := lt_of_not_ge eq
  have ne : i≠j := fun a=> l.ne (congrArg y a.symm)
  let S := ∑ k,y k
  have hs : 0<S := sum_pos (fun k _=>pos y hy k) e
  have v : y i+((n:ℝ)-1)*y j ≤ S := by
    have q : ∑ _ ∈ univ.erase i,y j ≤ ∑ k ∈ univ.erase i,y k :=
      sum_le_sum (fun k _=>hj k (mem_univ k))
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
      Nat.cast_sub hn',Nat.cast_one] at q
    unfold S;linarith only [q,sum_erase_add univ y (mem_univ i)]

  let U := 1+S
  let B := (1+n*y i)*(1+n*y j)
  let D := (n:ℝ)^2*(y i*y j)-1
  have hu0 : 0<U := by unfold U;positivity
  have b0 : 0<B := by unfold B;positivity
  have qr : (n:ℝ) ≤ S := by
    have d := ge1 univ e.card_pos y (pos y hy) py.ge
    simpa [S] using d
  have fp := sumPair y ne (fun a=>1/(1+n*a))
  have f0 := pair n _ _ _ B pn ha hb rfl rfl
  change (∑ i,1/(1+n*y i))+1/U < 1 at sm
  rw [fp,f0] at sm
  have hrest : 0≤∑ k∈R i j,1/(1+n*y k) := sum_nonneg (by intro k _; have := pos y hy k; positivity)
  have ab : 1/U<D/B := by unfold D;linarith only [sm,hrest]
  have LL : B<D*U := by simpa using (div_lt_div_iff₀ hu0 b0).mp ab
  have pd : 0<D := pos_of_mul_pos_left (b0.trans LL) hu0.le
  have lower (hp : y i*y j≤1) : (n:ℝ)-1+y i+y j ≤ U := by
    have cr : (R i j).card=n-2 := by
      unfold R
      rw [card_erase_of_mem (by simp [ne.symm]),card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
      omega
    have pr : 1 ≤ ∏ k∈R i j,y k := by
      have t := prodPair y ne id
      simp only [id] at t
      have rr : 0≤∏ k∈R i j,y k := prod_nonneg (fun k _ => (pos y hy k).le)
      linarith only [t,py,mul_le_mul_of_nonneg_right hp rr]
    have g := ge1 (R i j) (by omega) y (pos y hy) pr
    rw [cr,Nat.cast_sub (by omega : 2≤n),Nat.cast_ofNat] at g
    have t := sumPair y ne id
    simp only [id] at t
    unfold U S
    linarith only [t,g]
  have hn3 : (3:ℝ)≤n := by exact_mod_cast hn
  have gap : B^2<n*D*U^2 := crit n (y i) (y j) U B hn3 hb l (by unfold U;linarith)
    (by unfold U;linarith) rfl lower LL
  have po : 0 < (n:ℝ)*D := mul_pos pn pd
  have g : B^2/(n*D)/(y i*y j)*(y i*y j)<U^2 := by
    rw [div_mul_cancel₀ _ (mul_pos ha hb).ne']
    exact (div_lt_iff₀ po).mpr (by linarith only [gap])
  obtain ⟨u,w,hu,hu',hw,hw',hw1,hw2,hw3⟩ := shift _ _ _ _ hb l hu0 g
  let z := edit y i j u w
  have hz : z∈T := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro k
      change x r ≤ edit y i j u w k
      unfold edit
      split_ifs
      · exact le_trans (hy.1.1 j) hu
      · exact le_trans (hy.1.1 j) hw
      exact hy.1.1 k
    · intro k
      change edit y i j u w k ≤ x t
      unfold edit
      split_ifs
      · exact le_trans hu' (hy.1.2 i)
      · exact le_trans hw' (hy.1.2 i)
      exact hy.1.2 k
    change ∏ i,z i=1
    have val := prodEdit y ne id u w
    have val2 := prodPair y ne id
    simp only [id,hw1] at val val2
    exact val.trans (val2.symm.trans py)

  let V := 1+∑ i,z i
  let A := (1+n*u)*(1+n*w)
  have pu := hb.trans_le hu
  have pw := hb.trans_le hw
  have pa : 0<A := by unfold A;positivity
  have pv : 0<V := by
    have p := sum_pos (s:=univ) (fun i _=>pos z hz i) e
    unfold V; positivity
  have db : V=U+(u+w)-(y i+y j) := by
    have a1 := sumEdit y ne id u w
    have a2 := sumPair y ne id
    simp only [id] at a1 a2
    unfold V U z S;linarith only [a1,a2]
  rw [←db,div_mul_cancel₀ _ (mul_pos ha hb).ne'] at hw3
  have dt : 0<U-V := by linarith
  have et : B-A=(n:ℝ)*(U-V) := by
    unfold A B
    rw [db]
    linarith only [show (n:ℝ)^2*(u*w)=(n:ℝ)^2*(y i*y j) by rw [hw1]]
  have lt : A<B := sub_pos.mp (et.symm ▸ mul_pos pn dt)
  have gg : A*B < U*V*(n*D) := by
    linarith only [(div_lt_iff₀ po).mp hw3,mul_lt_mul_of_pos_right lt b0]
  have q : 1/V-1/U<D/A-D/B := by
    rw [div_sub_div _ _ pv.ne' hu0.ne',div_sub_div _ _ pa.ne' b0.ne']
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    rw [mul_comm A D,←mul_sub,et]
    linarith only [mul_pos (sub_pos.mpr gg) dt]
  have ff : F z < F y := by
    change (∑ k,1/(1+n*z k))+1/V < (∑ k,1/(1+n*y k))+1/U
    unfold z
    rw [sumEdit y ne (fun a=>1/(1+n*a)) u w,fp,f0,pair n u w _ A pn pu pw hw1 rfl]
    unfold D at q
    linarith only [q]
  exact (not_lt.mpr (hm hz)) ff

end
end V413

#print axioms V413.q413
