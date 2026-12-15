module
public import P.PrimeFieldCondition_M93139

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Core
open w_arith

theorem prime_field_reduction_of_growth_duality {constantSizeC_1 : ℕ → ℕ} (hM : exists_polynomial_trace_realization_2) (hC : constant_size_condition constantSizeC_1)
    (h_loc_4235 : determinant_power_bound_1) (h_loc_10636 : determinant_power_condition) (h_loc_18763 : determinant_power_bound)
    (h_arg_3734 : w_arith.exists_symplectic_action_with_shift.cartier_image_condition.GrowthDualityHypotheses) (hAlg : w_arith.exists_symplectic_action_with_shift.cartier_image_condition.filtered_coordinates_of_growth_duality) (h_arg_7487 : w_arith.exists_symplectic_action_with_shift.cartier_image_condition.arithmetic_coeff_condition)
    (h_loc_22416 : w_arith.exists_symplectic_action_with_shift.cartier_image_condition.polynomial_reduction_condition_8) (h_arg_10355 : local_arithmetic_of_indexed_substitution)
    (h_arg_8497 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial.witt_lift_polynomial_condition p K)
    (h_loc_4486 : prime_field_condition_5) (h_arg_8568 : prime_field_condition_13) : AbcStatement_1.abc_field_inequality :=
  h_arg_8568 (h_loc_4486 h_arg_8497 (h_arg_10355 (h_loc_22416 h_arg_3734 (h_arg_7487 (finite_family_bound_of_list_bound hM hC) (h_loc_18763 (h_loc_10636 h_loc_4235)) h_arg_3734 (hAlg h_arg_3734)))))

end w_arith.exists_symplectic_action_with_shift.Core
