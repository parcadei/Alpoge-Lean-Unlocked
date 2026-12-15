import P.FinsumOverFiberEqBaseAddIte_M05258
import P.AnalyticLocalSection_M40789
import P.HomCongruenceOfTraceNondegenerate_M06896

namespace ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open w_arith w_arith.V NumberFieldPolynomials_7.FiltrationBreakpoints w_arith.V.EffectiveForm_1

structure MatrixChoicePrinciples : Prop where
  exists_small_separating_set : local_section_absolute_value_condition
  indexed_block_matrix : absolute_value_condition_11
  choice : etale_solution_polynomial_height_condition
  sections : absolute_value_of_elimination_and_substitution
  model : siegel_generator_step_growth_transfer
  gate : etale_solution_uniform_height_condition

theorem matrix_choice_of_polynomial_elimination (s : MatrixChoicePrinciples) (span : PolynomialAlgebra_2.polynomial_model_condition_3) (bounded : bombieri_lang_height_conjecture_1)
    (exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds)
    (aux : fraction_generator_mv_polynomial_condition) (h_loc_24002 : polynomial_substitution_condition_2) (tensor : mv_polynomial_criterion_2) {a : ℕ}
    (point : arithmetic_polynomial_condition_14 a (hom_congruence_of_trace_nondegenerate a 6)) (formula : number_field_polynomial_size_condition_2 a (hom_congruence_of_trace_nondegenerate a 7)) :
        StableLiftFamily (hom_congruence_of_trace_nondegenerate a 8) (arithmetic_polynomial_bound_3 a) :=
  fun _ h => s.gate exists_bihomogeneous_coordinates (s.choice s.exists_small_separating_set s.indexed_block_matrix)
      (s.sections span s.indexed_block_matrix aux h_loc_24002 tensor) a _ _
    (siegel_generator_step_of_le exists_bihomogeneous_coordinates h) (s.model bounded exists_bihomogeneous_coordinates a _ _ (siegel_generator_step_of_le exists_bihomogeneous_coordinates fun _ => le_rfl) point) formula

structure TangentMatrixConditions : Prop where
  integer : correspondence_of_bounded_coordinates
  witt_transform_of_linear_independent : trace_bound_reduction
  simple : has_algebraic_relation
  specializes_to_endomorphism_polynomial : arithmetic_elimination_condition
  relation : arithmetic_coefficient_bound
  height : has_polynomial_witness
  mono : s_integer_polynomial_condition
  differential_family_estimate_2 : arithmetic_polynomial_bound_24
  presentation_relation : bounded_polynomial_coordinates_and_derivatives
  step : cone_tangent_specialization_condition
  exists_supported_symplectic_reduction : number_field_height_bound_condition
  bound : sharp_abc_number_field_polynomial_condition

theorem sharp_abc_reduction (s : TangentMatrixConditions) (exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds) (gate : ∀ a, arithmetic_polynomial_bound_3 a (hom_congruence_of_trace_nondegenerate a 8))
    (symbols : bounded_directional_polynomial_tests)
    (hD : IntegralPolynomialModel.is_number_ring_bound IntegralPolynomialModel.is_number_ring_bound.integral_extension_bound_5) (int_109 : IntegralPolynomialModel.growth_function_condition_1
        IntegralPolynomialModel.number_field_integrality_bound) (hM : IntegralPolynomialModel.shadow_and_coordinate_bounds_mono) :
    (∀ d n : ℕ, AbcStatement_1.SharpInequalityAt_1 d (1 / (n + 1)) (sharp_abc_all_degrees d n)) ∧ AbcStatement_1.polynomial_specialization_condition_8 :=
  have main := s.exists_supported_symplectic_reduction hD int_109 hM (s.step s.simple
    (s.differential_family_estimate_2 s.specializes_to_endomorphism_polynomial s.relation) s.presentation_relation s.height s.mono symbols (s.witt_transform_of_linear_independent exists_bihomogeneous_coordinates s.integer gate))
  ⟨main, fun d n F _ _ hF x h0 h1 => (main d n F hF x h0 h1).trans
      (add_le_add le_rfl (Nat.cast_le.2 (s.bound d n)))⟩

end ExplicitBounds_1.NumberFieldPolynomials_7.dedekind_domain_field_condition_2
