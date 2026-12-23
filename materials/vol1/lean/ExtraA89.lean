import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Data.Real.Basic

namespace VolOneA
open MvPolynomial

theorem elementary_symmetric (n : ℕ) (p : symmetricSubalgebra (Fin n) ℝ) :
    ∃ q : MvPolynomial (Fin n) ℝ, esymmAlgHom (Fin n) ℝ n q = p :=
  esymmAlgHom_surjective ℝ (show Fintype.card (Fin n) ≤ n by simp) p


end VolOneA

#print axioms VolOneA.elementary_symmetric
