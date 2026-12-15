import P.ArithmeticAction_M05916
import P.AevalPderivPolynomialAeval_M42675
set_option autoImplicit false

namespace SmoothHypersurfaces_1
open MvPolynomial
theorem valuation_extension_3 : substitution_and_coefficient_derivation_laws := fun _ A _ F =>
  ⟨binary_lie_comparison_property.tendsto_of_flat_valuation_transfer F, fun g h => binary_lie_comparison_property.mul g h F, fun g _ => binary_lie_comparison_property.hom g F, fun a g _ => binary_lie_comparison_property.exists_polynomial_of_unit_derivative g F a, binary_lie_comparison_property.analytic_reduction_of_algebraic_bounds F,
    fun _ _ f => ⟨fun g => binary_lie_comparison_property.exists_map_of_cone_preserving g F f, fun Y => binary_lie_comparison_property.map_linear_vector_field Y F f, fun I => Matrix.ext fun q r => binary_lie_comparison_property.coordinate_measure F f r.1 r.2 (I q), binary_lie_comparison_property.map_eval_coefficients F f, binary_lie_comparison_property.matrix_map_symm_map_1 F f⟩,
    fun Y I q => binary_lie_comparison_property.co Y F (I q), fun g x j => binary_lie_comparison_property.eval_pderiv_linear_substitution_1 g F (RingHom.id A) x j, fun S g => binary_lie_comparison_property.fg_adjoin_and_is_transcendence_basis g F S,
    fun _ _ _ D => ⟨binary_lie_comparison_property.bounded_polynomial_projection F D, fun _ H α o => H fun z => o ((binary_lie_comparison_property.bounded_polynomial_projection F D α).trans (by rw [z, map_zero])), fun g => binary_lie_comparison_property.aev_100 g F D fun p => binary_lie_comparison_property.bounded_polynomial_projection p D,
      fun g => (binary_lie_comparison_property.aev_100 g.val F D (Δ := derive_coefficients D) fun p => binary_lie_comparison_property.bounded_polynomial_projection p D).trans (congrArg _ (by
        rw [arithmeticAction_1, binary_lie_comparison_property.ac, Units.mul_inv_cancel_left]
        rfl))⟩⟩
end SmoothHypersurfaces_1
