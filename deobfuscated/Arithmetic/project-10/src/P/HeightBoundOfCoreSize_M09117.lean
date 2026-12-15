import P.GrowthDualityHypothesesOfSizeBounds_M62625
import P.TriplePlaceFamilyBoundLtTower_M77746
import P.GhostComponentSupportIdentity_M67024

namespace w_arith.exists_symplectic_action_with_shift.four_term_bounds
open w_arith.E.ValuationOperatorBounds

theorem core_size_bound_mono {S N S' N' : ℕ} (hS : S ≤ S') (hN : N ≤ N') : core_size_bound S N ≤ core_size_bound S' N' :=
  (Function.monotone_iterate_of_id_le le_power_product_bound hS N).trans
    (Monotone.iterate (f := pow_mul_pow_mem) (fun _ _ h => Nat.mul_le_mul (Nat.succ_le_succ h) h) S' hN)

theorem indicator_decomposition_core_bound (S N S' N' : ℕ) (hS : S ≤ S') (hN : N ≤ N') : IndicatorDecomposition.homogeneous_witness_in_threshold_ideal S N (core_size_bound S' N') := by
  intro p _ hp K _ _ _ ι _ _ dep Q γ h1 h2 h3 h4 h5
  obtain ⟨h, δ, a, b, c, d⟩ := w_arith.E.ValuationOperatorBounds.InseparableResidueComparison.polynomial_action_condition_holds S N p ((core_size_bound_mono hS hN).trans_lt hp) K ι dep Q γ h1 h2 h3 h4 h5
  exact ⟨h, δ, a, b, c.trans (core_size_bound_mono hS hN), d⟩

theorem height_bound_of_core_size : height_bound_composition (kernel_vector_bound core_size_bound) (kernel_vector_bound_1 core_size_bound) :=
  specialization_of_uniform_tuple_estimate IndicatorDecomposition.univariate_specialization IndicatorDecomposition.indicator_decomposition_polynomial_identity IndicatorDecomposition.polynomial_expansion_criterion IndicatorDecomposition.polynomial_degree_estimate_8 IndicatorDecomposition.indicator_decomposition_support_bound
    ideal_parameter_bound.presentation_support_restriction growth_duality_hypotheses_of_size_bounds (submodule_fg_of_finite_dimensional_containment.matrix_determinant_condition_1 finite_matrix_criterion_2) ideal_parameter_bound.prime_submodule_property_holds ideal_parameter_bound.integral_polynomial_model_criterion
    ideal_parameter_bound.symplectic_ideal_parameter_criterion ideal_parameter_bound.iterated_degree_bound indicator_decomposition_core_bound

theorem dedekind_core_size_bound : size_growth_condition genus_degree_bound_1 :=
  dedekind_bound_of_uniform_tuple_estimate growth_duality_hypotheses_of_size_bounds ideal_parameter_bound.finite_family_criterion_4 ideal_parameter_bound.polynomial_support_estimate_5 ideal_parameter_bound.polynomial_transformation_criterion ideal_parameter_bound.integral_model_arithmetic_polynomial_condition ideal_parameter_bound.commuting_nilpotent_derivation_reduction ideal_parameter_bound.integral_model_prime_criterion
    ideal_parameter_bound.iterated_degree_bound

end w_arith.exists_symplectic_action_with_shift.four_term_bounds
