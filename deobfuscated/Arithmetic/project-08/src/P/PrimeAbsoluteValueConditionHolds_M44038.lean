module
public import P.DerivationExtensionCriterion_M12791
public import P.CoarseningBoundMono_M61737
public import P.MatrixBoundOfPivot_M39774
public import P.PrimeAbsOfIntegralityAndExtensionLaws_M12080
public import P.AlgOfSizeMono_M95399
public import P.AlgOfSizeMono_M08969
public import P.SumSmulDerivationApply_M95506
public import P.EffectiveFormBoundMono_M90518
public import P.EffectiveFormBoundMono_M48368
public import P.AlgOfSizeMono_M27139
public import P.DenEqOneOfPadicNormLeOne_M70588
public import P.AlgOfSizeMono_M89312
public import P.DerivationSpanVanishesOnSubfield_M80845
public import P.EffectiveFormBoundMono_M44229
public import P.AlgOfSizeMono_M79444

@[expose] public section

namespace w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime.PlaneCurveAtInfinity

theorem prime_matrix_estimate_2 : block_normalization_of_lift := prime_matrix_estimate_of_absolute_values

theorem prime_value_bound : determinant_bounds_of_block_normalization := prime_absolute_value_estimate

theorem prime_absolute_value_condition_holds_2 : prime_abs_of_extension_laws := prime_abs_of_integrality_and_extension_laws

theorem prime_extension_estimate : local_prime_condition_2 := prime_extension_estimate_of_polynomials

theorem prime_comparison_bound : local_jacobian_bounds_of_derivation_data := prime_absolute_value_principle

theorem finite_submodule_property_2 : is_prime_absolute_value := prime_absolute_value_law

theorem prime_absolute_value_bound_holds : absolute_value_poly_condition_of_lift := prime_polynomial_bound_15

theorem prime_height_estimate : adapted_basis_of_log_derivative_data := prime_height_estimate_of_polynomials

theorem prime_abs_value_condition_holds : prime_abs_value_condition_2 := prime_abs_value_condition_holds_1

theorem prime_norm_estimate_2 : rational_height_bound_of_extension_laws := prime_norm_estimate_of_primality

theorem finite_log_estimate_6 : logarithmic_sum_condition := finite_log_estimate_of_polynomials

theorem prime_absolute_value_formula : local_prime_absolute_condition := prime_submodule_bound

theorem prime_absolute_value_condition_holds_1 : prime_absolute_value_condition_15 := prime_absolute_value_comparison

theorem prime_absolute_value_condition_holds_3 : arithmetic_polynomial_of_padic_section := prime_absolute_value_bound_5

theorem all : block_normalization_of_lift ∧
    determinant_bounds_of_block_normalization ∧
    prime_abs_of_extension_laws ∧
    local_prime_condition_2 ∧
    local_jacobian_bounds_of_derivation_data ∧
    is_prime_absolute_value ∧
    absolute_value_poly_condition_of_lift ∧
    adapted_basis_of_log_derivative_data ∧
    prime_abs_value_condition_2 ∧
    rational_height_bound_of_extension_laws ∧
    logarithmic_sum_condition ∧
    local_prime_absolute_condition ∧
    prime_absolute_value_condition_15 ∧
    arithmetic_polynomial_of_padic_section :=
  ⟨prime_matrix_estimate_of_absolute_values,
    prime_absolute_value_estimate,
    prime_abs_of_integrality_and_extension_laws,
    prime_extension_estimate_of_polynomials,
    prime_absolute_value_principle,
    prime_absolute_value_law,
    prime_polynomial_bound_15,
    prime_height_estimate_of_polynomials,
    prime_abs_value_condition_holds_1,
    prime_norm_estimate_of_primality,
    finite_log_estimate_of_polynomials,
    prime_submodule_bound,
    prime_absolute_value_comparison,
    prime_absolute_value_bound_5⟩

end w_arith.V.EffectiveHeightBounds.is_surjective_mod_prime.PlaneCurveAtInfinity
