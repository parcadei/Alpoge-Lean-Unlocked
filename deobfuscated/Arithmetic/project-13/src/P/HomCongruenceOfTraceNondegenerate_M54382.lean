import P.PolynomialSizeBounds_M87570
import P.PolynomialExpressionBoundMapOfMonomial_M25788
import P.AbcNaturalInequalityOfTower_M12451
import P.PrimitiveElementConstant_M71569

namespace w_arith.V.CoprimeSumHypotheses
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.FiniteIndexData

def nat_growth_condition : Prop := weighted_order_bound.uniform_cardinality_bound DifferentialHypotheses (PrimeSumEstimates.prime_residue_bound_of_binary_bound PrimeSumEstimates.log_count_bound) → block_size_condition blockSize_1 →
  IntegralMatrixWitness uniform_parameter_bounds_by_powers
def natural_growth_condition_1 : Prop := local_taylor_congruence.mv_polynomial_degree_condition_3 → MultivariatePolynomialCoefficients.IntegralPolynomialTests → ∀ a G G', SiegelGeneratorStep a G G' → number_field_relation_condition_2 a G'

def hom_congruence_of_trace_nondegenerate (a i : ℕ) : ℕ → ℕ := (power_growth_bound a)^[9 ^ i]

variable {a i j : ℕ}

theorem siegel_generator_step_of_le (exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds) {G : ℕ → ℕ} (h : ∀ b, hom_congruence_of_trace_nondegenerate a (i + 1) b ≤ G b) : SiegelGeneratorStep a (hom_congruence_of_trace_nondegenerate a i) G :=
  ((exists_bihomogeneous_coordinates a).2.2 _ (exists_bihomogeneous_coordinates a).1).2.2.2 i G h

theorem siegel_generator_step_of_iterate_gap (exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds) (h : i < j := by norm_num) : SiegelGeneratorStep a (hom_congruence_of_trace_nondegenerate a i) (hom_congruence_of_trace_nondegenerate a j) :=
  siegel_generator_step_of_le exists_bihomogeneous_coordinates fun b => ((exists_bihomogeneous_coordinates a).2.2 _ (exists_bihomogeneous_coordinates a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

structure BihomogeneousComplexityBounds : Prop where
  exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds
  finrank_span_aeval_le : number_field_polynomial_condition_68
  complex_matrix_reduction_consequences : IntegralMatrixEstimates
  curve_equation_bounds : nat_growth_condition
  wide : bihomogeneous_number_field_polynomial_condition
  model_lifting_principles_1 : number_field_polynomial_complexity_condition
  bounded_representation_of_valuation_tests : prime_bound_of_siegel_step_1
  exists_bounded_rational_representation : bihomogeneous_height_condition
  root : height_condition_of_siegel_generator_step
  trace : polynomial_condition_of_siegel_step_height
  submodule_descent : field_condition_of_siegel_step_polynomials
  cover : bihomogeneous_arithmetic_polynomial_condition_1
  effective_form_of_lift : natural_growth_condition_1
  exists_derivation_test_family : arithmetic_polynomial_condition_3
  vanishing : polynomial_size_number_field_degree_condition
  components : polynomial_size_arithmetic_bound_1
  one : arithmetic_polynomial_integrality
  norm : arithmetic_polynomial_bound_11
  taylor : arithmetic_polynomial_height
  family : arithmetic_polynomial_vanishing
  integral_matrix_witness_6 : IntegralMatrixWitness computability_condition_1
  formula : arithmetic_polynomial_condition_2

theorem effective_coset_estimate (s : BihomogeneousComplexityBounds)
    (curve_equation_bounds : weighted_order_bound.uniform_cardinality_bound DifferentialHypotheses (PrimeSumEstimates.prime_residue_bound_of_binary_bound PrimeSumEstimates.log_count_bound)) (pass : block_size_condition blockSize_1)
    (clear : local_taylor_congruence.mv_polynomial_degree_condition_3) (elim : MultivariatePolynomialCoefficients.IntegralPolynomialTests) (lifts : number_field_polynomial_condition_4) (sizes : ArithmeticReduction.etale_chart_absolute_value_condition) (a : ℕ) :
    StableLiftFamily (hom_congruence_of_trace_nondegenerate a 7) (number_field_polynomial_size_condition_2 a) := by
  have up : ∀ i j, i < j → SiegelGeneratorStep a (hom_congruence_of_trace_nondegenerate a i) (hom_congruence_of_trace_nondegenerate a j) := fun _ _ h => siegel_generator_step_of_iterate_gap s.exists_bihomogeneous_coordinates h
  have leaf : ∀ {P}, IntegralMatrixWitness P → ∀ j, P (hom_congruence_of_trace_nondegenerate a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have scaled_span_pow_mul_mem : ∀ b Q, hom_congruence_of_trace_nondegenerate a 2 (b + Q) ≤ (Q + 2) ^ hom_congruence_of_trace_nondegenerate a 2 b := fun b Q => by
    have := s.finrank_span_aeval_le a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have wi := s.wide a _ _ (up 1 2 (by norm_num)) (leaf (s.curve_equation_bounds curve_equation_bounds pass) 0)
  have st := s.model_lifting_principles_1 a _ _ (up 2 3 (by norm_num)) scaled_span_pow_mul_mem wi (leaf s.complex_matrix_reduction_consequences.algebra 1) (leaf s.complex_matrix_reduction_consequences.short 1)
    (leaf s.complex_matrix_reduction_consequences.exi_118 1)
  have map_tensor_action_1 := s.bounded_representation_of_valuation_tests a _ _ (up 3 4 (by norm_num)) (leaf s.complex_matrix_reduction_consequences.witt_bound_of_growth_duality 2) (leaf s.complex_matrix_reduction_consequences.exi_118 2) st
  have bounded_relation_complexity_of_section_coordinate := s.exists_bounded_rational_representation a _ _ (up 4 5 (by norm_num)) map_tensor_action_1 (leaf s.complex_matrix_reduction_consequences.merge 3) (leaf s.complex_matrix_reduction_consequences.presentation_relation 3)
    (leaf s.complex_matrix_reduction_consequences.input 3) (leaf s.complex_matrix_reduction_consequences.exi_118 3) (leaf s.complex_matrix_reduction_consequences.height 3)
  have transformed_chart_value := s.root a _ _ (up 0 1 (by norm_num))
  have de := s.submodule_descent a _ _ (up 2 5 (by norm_num)) (s.trace a _ _ (up 1 2 (by norm_num)) transformed_chart_value)
  have pr := s.cover lifts a _ _ (up 5 6 (by norm_num)) (leaf s.complex_matrix_reduction_consequences.weights 4) (leaf s.complex_matrix_reduction_consequences.base 4) de bounded_relation_complexity_of_section_coordinate
  have fa := s.family (s.one s.components s.vanishing) a _ _ (up 3 6 (by norm_num))
    (s.exists_derivation_test_family a _ _ (up 1 3 (by norm_num)) transformed_chart_value)
    (s.norm a _ _ (up 2 3 (by norm_num)) (s.exists_derivation_test_family a _ _ (up 1 2 (by norm_num)) transformed_chart_value))
    (s.taylor clear a _ _ (up 1 3 (by norm_num)) (leaf s.complex_matrix_reduction_consequences.witt_polynomial_lift_2 0))
    (s.effective_form_of_lift clear elim a _ _ (up 0 3 (by norm_num)))
  exact fun _ h => s.formula sizes a _ _ (siegel_generator_step_of_le s.exists_bihomogeneous_coordinates h) fa (leaf s.integral_matrix_witness_6 5) pr

theorem substitution_and_polynomial_criterion (initial : polynomial_relation_condition_13) (linear : polynomial_family_hypothesis_2) (matrix_entry_poly : derivation_finset_family_compatibility)
    (witt_polynomial_lift_2 : polynomial_frame_of_family) (h_loc_24002 : substitution_condition_of_polynomial_frame) (intermediate_field_valuation_spec : witt_coordinate_ring_condition) (order : multivariate_relation_property_1)
    (exists_chart_for_parameter_fiber : polynomial_lifting_of_family_and_relations) (tensor : polynomial_criterion_of_specialization_and_lift) : polynomial_substitution_condition_2 ∧ mv_polynomial_criterion_2 :=
  ⟨h_loc_24002 (witt_polynomial_lift_2 linear),
    tensor (intermediate_field_valuation_spec linear initial) (order linear initial (witt_polynomial_lift_2 linear)) matrix_entry_poly (exists_chart_for_parameter_fiber linear initial)⟩

end w_arith.V.CoprimeSumHypotheses
