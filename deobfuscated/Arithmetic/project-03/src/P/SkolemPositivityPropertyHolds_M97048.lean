import P.SkolemPositivityCriterion_M16422
import P.ExpPolynomialCoeffsZeroOfInitialZeros_M43828

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

theorem skolem_positivity_property_holds : skolem_positivity_property := by
  intro s β Q hβ h_ne_zero_1056 hQ
  exact exp_polynomial_coeffs_zero_of_initial_zeros ℂ (∑ i, ((Q i).natDegree + 1)) s β Q hβ h_ne_zero_1056 le_rfl
    fun k _ => hQ k

end w_arith.Roth_1.Positivity_1
