import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.Order.Rearrangement
namespace Additional
theorem second_derivative (a b : ℝ) (f : ℝ → ℝ)
    (h : DifferentiableOn ℝ f (Set.Icc a b))
    (h' : DifferentiableOn ℝ (deriv f) (Set.Icc a b))
    (h'' : ∀ x ∈ Set.Icc a b, 0 ≤ deriv (deriv f) x) :
    ConvexOn ℝ (Set.Icc a b) f :=
  convexOn_of_deriv2_nonneg' (convex_Icc a b) h h' h''
theorem rearrangement {n : ℕ} (a b : Fin n → ℝ) (ha : Monotone a) (hb : Monotone b)
    (σ : Equiv.Perm (Fin n)) :
    ∑ i, a i*b (σ i) ≤ ∑ i, a i*b i :=
  (ha.monovary hb).sum_mul_comp_perm_le_sum_mul
end Additional

#print axioms Additional.second_derivative
#print axioms Additional.rearrangement
