import P.IsQuasiperiodicLift_M63876
import P.ExistsExponentialCountingParameters_M20228
import P.PairingConditionOfAbsDetLe_M87100
import P.HypersurfaceCoefficientsOfPrimeConditi_M47849

set_option autoImplicit false
namespace PolynomialMethods.CoreProperties
open finite_scale_index PolynomialMethods.FiniteVariableFamily
variable (o : IsQuasiperiodicLift)
include o
theorem wei_121 (F : ℕ → ℕ) (g : GradedFractionGenerators F) : X.scale_dominance_valuation_extension (mem_succ_of_bounded_iteration^[784] F) ∧ X.finite_fiber_closure (mem_succ_of_bounded_iteration^[784] F) ∧ X.differential_growth_condition (mem_succ_of_bounded_iteration^[784] F) :=
  ⟨uniform_points_aux g (@matrix_measure_condition_holds (scaled_from_cols_weight_le g) o), exists_exponential_counting_parameters g (@differentiation_measure_condition (scaled_from_cols_weight_le g) o), chart_comparison_of_graded_generators g (@differentiation_finset_property (scaled_from_cols_weight_le g) o)⟩
theorem iterated_matrix_growth_of_graded_generators (F : ℕ → ℕ) (g : GradedFractionGenerators F) : PolynomialGrowth.bounded_differential_witness_of_height_growth (mem_succ_of_bounded_iteration^[784] F) := polynomial_map_differential_condition.matrix_growth_of_iterated_bound g (@polynomial_derivative_linear_independence (scaled_from_cols_weight_le g) o)
theorem exists_padic_embedding_norm_ge (F : ℕ → ℕ) (g : GradedFractionGenerators F) : PolynomialGrowth.bounded_valuation_witness_of_le (mem_succ_of_bounded_iteration^[784] F) := polynomial_map_differential_condition.matrix_size_of_iterated_bound g (@differentiation_polynomial_property (scaled_from_cols_weight_le g) o)
theorem generating_triple_of_iteration (F : ℕ → ℕ) (g : GradedFractionGenerators F) (e : prime_finset_condition_6.hypersurface_bound_of_invariant_family F) : AdjointGeneratingTriple.bounded_field_extension_criterion (mem_succ_of_bounded_iteration^[784] F) :=
  polynomial_map_differential_condition.generating_triple_of_matrix_growth g (@differentiation_independence (scaled_from_cols_weight_le g) o) (@differentiation_polynomial_condition (scaled_from_cols_weight_le g) o) (@smooth_action_independence (scaled_from_cols_weight_le g) o) e
theorem analytic_sequence_of_auxiliary_hypotheses (exi_145 : polynomial_differential_condition_15.field_range_continuous_differential_condition) (has_deriv_at_linear_exp_action : polynomial_differential_condition_15.derivation_with_prescribed_basis_values) (ope_100 : polynomial_differential_condition_15.unit_ball_jacobian_sq_bound) (eval_complexity_bound : polynomial_differential_condition_15.polynomial_boundedness) (tb : W.valued_field_descent) (commuting_span_involution_bound : polynomial_differential_condition_15.matrix_growth_condition_1) (uniform_bound_self_adjoint_integral_matrix : polynomial_differential_condition_15.differential_operator_continuity_condition) (S : DerivationEmbeddingInvariance) (bounded_complexity_polynomial_locus : polynomial_differentiation_condition_1.theta_relation_condition_2 S)
    (bounded_relation_complexity_of_section_coordinate : W.theta_valuation_condition S) (F : ℕ → ℕ) (g : GradedFractionGenerators F) : X.period_function_space_2 (mem_succ_of_bounded_iteration^[784] F) S := fun D n R c a b => by
  letI := scaled_from_cols_weight_le g
  exact (theta_bound_of_differential_continuity o.finite_extension_differential_condition (valued_polynomial_property_3 o) bounded_complexity_polynomial_locus bounded_relation_complexity_of_section_coordinate o.scale_abs_value_condition (analytic_differential_condition_holds_6 o) exi_145 has_deriv_at_linear_exp_action ope_100 eval_complexity_bound tb commuting_span_involution_bound uniform_bound_self_adjoint_integral_matrix (differentiation_independence o) (differentiation_polynomial_condition o) (smooth_action_independence o)
    (adjoint_weight_basis_independent o) (polynomial_differentiation_matrix_bound o) (adjoint_weight_basis_integrality o) D n R c a b).imp fun _ h => ⟨h.1.trans (pullback_height_le_iterate g (by decide) R), h.2⟩
end PolynomialMethods.CoreProperties
