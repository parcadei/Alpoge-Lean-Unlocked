import P.LogResidueNormAndArithmeticBounds_M47644
import P.AevalTernarySpecialization_M27203
import P.PolynomialEstimateMul_M22655
import P.BivariateSpecializationEqSum_M17721
import P.NumberFieldHeightConditionHolds_M97357
import P.FactorialExponentialBound_M63289
import P.CommutatorMapZero_M43808

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open MvPolynomial NumberField w_arith.translated_modular_norm w_arith.ridout_form_condition

theorem derivative_bezout_constant_bound : binary_form_bezout_constant_bound := by
  intro F _ _ q j G B hq hG hsq hei_103 hB h_loc_16179
  have h_exists_63 : binary_polynomial_component j G = finite_polynomial_system_estimate (j : 𝓞 F) G := rfl
  obtain ⟨hhom, -, -, is_unit_of_matrix_base_change, -⟩ := ridout_polynomial_bound_1 (𝓞 F) (j : 𝓞 F) G
  have h_le_1978 : Squarefree (map (algebraMap (𝓞 F) F) (binary_polynomial_component j G)) := by
    rw [h_exists_63, is_unit_of_matrix_base_change, map_natCast]
    exact polynomial_estimate_transfer ridout_polynomial_bound_1 F _ _ hsq
  exact number_field_polynomial_reduction_of_height_data bounded_height_point_exists number_field_height_condition_holds_3 number_field_degree_condition_holds F q (binary_polynomial_component j G) B hq (hhom q hG) h_le_1978 hei_103 hB h_loc_16179

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
