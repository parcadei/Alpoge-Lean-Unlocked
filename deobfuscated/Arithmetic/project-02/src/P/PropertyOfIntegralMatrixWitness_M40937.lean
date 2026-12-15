import P.HomCongruenceOfTraceNondegenerate_M54382
import P.ExistsGeometricBoundOfGenerators_M09459
import P.FieldPointPolynomialReduction_M92373

namespace w_arith.V.CoprimeSumHypotheses
open w_arith.V.EffectiveForm_1

structure BihomogeneousHeightBounds : Prop where
  exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds
  height : IntegralMatrixWitness quot_of_size_height_bound
  root : IntegralMatrixWitness Lang_1.specialized_root_height_bound
  kernel : IntegralMatrixWitness bounded_kernel_vector
  inverse : IntegralMatrixWitness integral_mv_polynomial_bound
  parameters : polynomial_estimate_of_step_and_bounded_kernel
  factor : arithmetic_polynomial_estimate_13
  generator : valuation_extension_polynomial_height_condition
  model : arithmetic_polynomial_of_siegel_step

structure PolynomialRelationHypotheses : Prop where
  linear : IntegralPolynomialCoordinates.is_algebraic_integer
  relation : IntegralPolynomialCoordinates.relation_coeff_weight_filtration
  zeros : IntegralPolynomialCoordinates.number_field_integrality_condition_8
  rank : IntegralPolynomialCoordinates.integral_number_field_condition
  small : IntegralPolynomialCoordinates.number_field_extension_of_elimination
  transfer : IntegralPolynomialCoordinates.index_block_hypothesis
  degree : integral_basis_of_siegel_generator_step
  witness : integral_extension_condition_4
  bounded_forms : integral_norm_condition_1
  traces : integral_basis_condition_2
  analytic_family_specialization_1 : exponential_arithmetic_degree_bound_1
  fields : number_field_integrality_condition_34

structure TangentMatrixConditions : Prop where
  tangent : IntegralMatrixWitness effective_growth_condition_2
  next : polynomial_condition_of_siegel_step
  minimal_polynomial_condition : siegel_generator_lifting
  minimal_polynomial_condition_11 : polynomial_evaluation_bound_3
  local_exponent_sum_sub_correction : field_point_polynomial_reduction
  witt_transform_of_linear_independent : number_field_polynomial_condition_140
  deg_101 : scaled_polynomial_size_le_degree_growth
  frames : has_integral_coefficients
  valuation_monomial_lt_comparison : number_field_polynomial_condition_84

variable (s : BihomogeneousHeightBounds) (a : ℕ)
include s

theorem property_of_integral_matrix_witness {P : (ℕ → ℕ) → Prop} (h : IntegralMatrixWitness P) (j : ℕ) : P (hom_congruence_of_trace_nondegenerate a (j + 1)) :=
  h a _ _ (siegel_generator_step_of_iterate_gap s.exists_bihomogeneous_coordinates j.succ_pos)

theorem polynomial_estimate_shift (j : ℕ) : valuation_extension_polynomial_estimate a (hom_congruence_of_trace_nondegenerate a (j + 2)) :=
  s.parameters a _ _ (siegel_generator_step_of_iterate_gap (i := 1) s.exists_bihomogeneous_coordinates (by omega)) (property_of_integral_matrix_witness s a s.kernel 0)

theorem valuation_extension_bound_three : valuation_extension_bound a (hom_congruence_of_trace_nondegenerate a 3) :=
  s.generator a _ _ (siegel_generator_step_of_iterate_gap (i := 2) s.exists_bihomogeneous_coordinates) (property_of_integral_matrix_witness s a s.height 1) (polynomial_estimate_shift s a 0)
    (s.factor a _ _ (siegel_generator_step_of_iterate_gap (i := 1) s.exists_bihomogeneous_coordinates) (property_of_integral_matrix_witness s a s.root 0) (property_of_integral_matrix_witness s a s.height 0))

theorem stable_lift_of_trace_congruence (lift : EffectiveHeightBounds.exponential_integrability_inequality.section_frame_intermediate_field_condition) (free : ParametricPolynomialPresentation.intermediate_field_polynomial_condition_57)
    (covers : ParametricPolynomialPresentation.field_elimination_condition) : StableLiftFamily (hom_congruence_of_trace_nondegenerate a 4) (arithmetic_polynomial_condition_14 a) := fun _ h =>
  s.model lift free covers a _ _ (siegel_generator_step_of_le s.exists_bihomogeneous_coordinates h) (property_of_integral_matrix_witness s a s.height 2) (polynomial_estimate_shift s a 1)
    (valuation_extension_bound_three s a) (property_of_integral_matrix_witness s a s.inverse 2)

theorem exponential_arithmetic_degree_bound (t : PolynomialRelationHypotheses) (lift : EffectiveHeightBounds.exponential_integrability_inequality.section_frame_intermediate_field_condition) (minpoly : Pol_100.siegel_family_integral_extension_condition_1)
    (place : FieldExtensionData.contraction_absolute_valuation_condition) (projection_mul_transport_absorb : FieldExtensionData.valuation_compatibility_with_absolute_values) (ext : FieldExtensionData.absolute_value_valuation_condition_1) :
    is_arithmetic_degree_bound a (hom_congruence_of_trace_nondegenerate a 9) fun g => 2 ^ hom_congruence_of_trace_nondegenerate a 9 g :=
  have rank := t.rank (t.zeros t.linear t.relation)
  have bounded_forms := t.bounded_forms a _ _ (siegel_generator_step_of_iterate_gap (i := 0) (j := 4) s.exists_bihomogeneous_coordinates)
  t.fields (t.transfer rank) (t.small rank) t.traces a _ _ (siegel_generator_step_of_iterate_gap (i := 4) s.exists_bihomogeneous_coordinates)
    (t.analytic_family_specialization_1 lift a _ _ (siegel_generator_step_of_iterate_gap (i := 3) s.exists_bihomogeneous_coordinates) (property_of_integral_matrix_witness s a s.height 2) (polynomial_estimate_shift s a 1)
      (valuation_extension_bound_three s a) (property_of_integral_matrix_witness s a s.inverse 2))
    (t.witness place projection_mul_transport_absorb ext a _ _ (siegel_generator_step_of_iterate_gap (i := 1) s.exists_bihomogeneous_coordinates)
      (t.degree t.linear minpoly a _ _ (siegel_generator_step_of_iterate_gap (i := 0) s.exists_bihomogeneous_coordinates))) bounded_forms.1 bounded_forms.2

theorem arithmetic_degree_bound_constant_two (u : TangentMatrixConditions) (cut : polynomial_relation_condition_1.CutOutInWeight_1) (finite_place_sum_bound : weighted_order_bound.directional_derivative_nonneg_criterion.intermediate_field_iteration_condition)
    (rankOne : weighted_order_bound.Moc_101.det_rank_one_update_bound) (le : has_negligible_height.height_approximation_condition_1) (gate : ∀ a, arithmetic_polynomial_bound_3 a (hom_congruence_of_trace_nondegenerate a 9))
    (normal : ∀ a, is_arithmetic_degree_bound a (hom_congruence_of_trace_nondegenerate a 9) fun g => 2 ^ hom_congruence_of_trace_nondegenerate a 9 g) : local_polynomial_bound_1 ∧ number_field_polynomial_condition_224 :=
  have frames := u.frames s.exists_bihomogeneous_coordinates le s.height u.tangent (u.local_exponent_sum_sub_correction finite_place_sum_bound rankOne) u.witt_transform_of_linear_independent u.deg_101 fun a =>
    u.minimal_polynomial_condition_11 a (hom_congruence_of_trace_nondegenerate a 9) (siegel_generator_step_of_iterate_gap (j := 10) s.exists_bihomogeneous_coordinates).1 (normal a) (gate a)
      (u.next cut a _ _ (siegel_generator_step_of_iterate_gap (i := 0) s.exists_bihomogeneous_coordinates))
      (u.minimal_polynomial_condition a _ _ (siegel_generator_step_of_iterate_gap (i := 2) s.exists_bihomogeneous_coordinates) (property_of_integral_matrix_witness s a s.root 1) (polynomial_estimate_shift s a 0))
  ⟨frames, u.valuation_monomial_lt_comparison frames⟩

end w_arith.V.CoprimeSumHypotheses
