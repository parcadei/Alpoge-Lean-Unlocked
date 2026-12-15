import P.ExistsAnalyticInverseAdd_M88610
import P.PrimeBoundOfValuationReduction_M61314
import P.PolynomialConditionOfCompatibility_M13156
import P.PeriodEmbeddingOfProjectiveCriterion_M68871
import P.FiniteOfSeparatingValuations_M72322
import P.BlockMatrixPosDef_M04731
import P.PolynomialSumRangeBound_M81118
import P.DyadicBoundMono_M74153

set_option autoImplicit false

namespace differentiable_function_integral_estimate.J
open SiegelGeometry BasicData

theorem eval_sum_elim_eq_algebra_map_mul : is_admissible_matrix.period_block_projection.local_basis_condition := is_admissible_matrix.period_block_projection.local_basis_of_reduction (matrix_vector_submodule_of_paired_core ⟨⟩)
theorem polynomial_criterion_of_local_basis : is_admissible_matrix.period_block_projection.polynomial_sum_rank_comparison := is_admissible_matrix.period_block_projection.wit_100.polynomial_criterion_of_local_basis (valuation_growth_of_paired_core ⟨⟩) (admissible_matrix_of_core ⟨⟩) (complex_matrix_hypotheses_of_core ⟨⟩) eval_sum_elim_eq_algebra_map_mul
theorem low : is_admissible_matrix.period_block_projection.polynomial_identity_condition_5 :=
  is_admissible_matrix.period_block_projection.wit_100.low (valuation_growth_of_paired_core ⟨⟩) (complex_matrix_identities ⟨⟩) (admissible_matrix_of_core ⟨⟩) (complex_matrix_hypotheses_of_core ⟨⟩) eval_sum_elim_eq_algebra_map_mul (is_admissible_matrix.period_block_projection.differential_condition_of_matrix_identities (complex_matrix_identities ⟨⟩)) polynomial_criterion_of_local_basis

theorem period_projection_of_finite_system (o : FiniteSystemHypotheses) (k : is_admissible_matrix.period_block_projection.arithmetic_family_specialization_condition) : is_admissible_matrix.period_block_projection.shifted_degree_bounds_of_bot :=
  is_admissible_matrix.period_block_projection.period_projection_of_finite_system (complex_matrix_identities ⟨⟩) (complex_matrix_hypotheses_of_core ⟨⟩) (G.valuative_field_condition_of_matrix_bounds measure_condition_nine.alg o.size)
    (is_admissible_matrix.period_block_projection.wit_100.period_embedding_of_projective_criterion (valuation_growth_of_paired_core ⟨⟩) (complex_matrix_identities ⟨⟩) (admissible_matrix_of_core ⟨⟩) (complex_matrix_hypotheses_of_core ⟨⟩) number_field_polynomial_spec_2 bracket_map_of_fixed_vector.alg trace_matrix_mul_vec_eq_zero.pair) o.polynomial_matrix_of_admissible (polynomial_arithmetic_of_auxiliary_conditions o.lie_102)
    (polynomial_condition_of_finite_system o) (is_admissible_matrix.period_block_projection.finite_of_separating_valuations (complex_matrix_identities ⟨⟩) (complex_matrix_hypotheses_of_core ⟨⟩) scalar_extension_condition_1.level_subgroup.ana_101) k
    (is_admissible_matrix.period_block_projection.trace_sum_mul_of_commute PolynomialMatrix_4.projection_sum_smul_eq_self (coefficient_norm_of_paired_core ⟨⟩) (complex_matrix_identities ⟨⟩) (uniform_valuation_of_paired_core ⟨⟩))

theorem valuation_descent_of_reduction (o : FiniteSystemHypotheses) (k : is_admissible_matrix.period_block_projection.arithmetic_family_specialization_condition) : witt_orbit_polynomial_growth_filtration ∧ orbit_weighted_height_condition :=
  is_admissible_matrix.subfield_descent.pass (valuation_growth_of_paired_core ⟨⟩) (complex_matrix_identities ⟨⟩) (admissible_matrix_of_core ⟨⟩) (complex_matrix_hypotheses_of_core ⟨⟩) (analytic_differential_condition_of_paired_core_1 ⟨⟩) number_field_polynomial_spec_2 bracket_map_of_fixed_vector.alg bracket_map_of_fixed_vector.multiadditive_extension
    (period_projection_of_finite_system o k)

end differentiable_function_integral_estimate.J
