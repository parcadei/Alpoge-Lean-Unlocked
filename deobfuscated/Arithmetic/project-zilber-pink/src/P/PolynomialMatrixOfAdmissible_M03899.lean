import P.ExistsAnalyticInverseAdd_M88610
import P.PolynomialMatrixOfAdmissible_M76607

set_option autoImplicit false

namespace differentiable_function_integral_estimate.J
open SiegelGeometry BasicData

theorem siegel_height_consequence : K.polynomial_derivative_condition_3 := fun _ _ _ g_of_lefschetz_and_symmetric_operators _ _ hτ h0 =>
  (PolynomialMatrix_4.Q.gen (PairedCoreConstructions.mv_polynomial_matrix_of_core ⟨⟩) (PairedCoreConstructions.binary_map_property_of_paired_core ⟨⟩) (PairedCoreConstructions.binary_polynomial_of_paired_core ⟨⟩) (PairedCoreConstructions.uniform_valuative_of_paired_core ⟨⟩)
    (PairedCoreConstructions.siegel_polynomial_condition_of_core ⟨⟩) (PairedCoreConstructions.padic_isometric_action_of_paired_core ⟨⟩) g_of_lefschetz_and_symmetric_operators.field_tower_polynomial_criterion g_of_lefschetz_and_symmetric_operators.exists_independent_descent hτ h0).imp
    fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem polynomial_matrix_of_admissible : finite_polynomial_family_for_frames :=
  K.polynomial_matrix_of_admissible number_field_polynomial_spec_2 PolynomialMatrix_4.com_108.cut siegel_height_consequence (valuation_extension_condition_of_paired_core_1 ⟨⟩) (admissible_mod_of_core ⟨⟩) (matrix_field_of_paired_core ⟨⟩) (weierstrass_function_of_paired_hypotheses ⟨⟩) (analytic_polynomial_condition_of_paired_core_1 ⟨⟩)
    (matrix_vector_submodule_of_paired_core ⟨⟩)

end differentiable_function_integral_estimate.J
