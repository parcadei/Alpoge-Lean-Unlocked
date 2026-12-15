import P.RankedValueSpace_M16746
import P.ExistsUniversalSupportPolynomial_M69354
import P.FgAdjoinAndIsTranscendenceBasis_M73880
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UniformPoints_1.FiniteFieldIndexing.Y
open IntegralPolynomialRelations_3 UniformPoints_1.W
theorem ranked_value_space_of_polynomial_relations (norm_bound_operator_action : UniformPoints_1.Y.differential_continuity_condition) (cont_diff_and_polynomial_of_linear_generators : IntegralPolynomialRelations_3.field_valuation_hypothesis) (h_arg_10645 : IntegralPolynomialRelations_3.number_field_place_condition_2) (ids : IntegralPolynomialRelations_3.independent_tuple_expression_bounds) (exi_145 : UniformBounds_1.mv_polynomial_elimination_condition) : UniformPoints_1.Y.RankedValueSpace := by
  obtain ⟨C, hC, norm_bound_operator_action⟩ := norm_bound_operator_action
  refine ⟨fun g => U 4 (C (U 40 (g + g)) + U 40 (g + g)), fun g => ?_, fun g K σ _ _ _ w s gt nb => ?_⟩
  · have a := has_normalized_inverse_data.cont_diff_at_complex_linear_apply (k := 19) (UniformPoints_1.ValuedPolynomialExtension_1.W.factor_pos_and_le 40 (g + g)) (.add (j := 0) (x := g) .measure_singleton_eq_zero .measure_singleton_eq_zero)
    exact (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (UniformPoints_1.ValuedPolynomialExtension_1.W.factor_pos_and_le 4 _) (.add (.cont_diff_at_complex_linear_apply (hC _) a) (a.mono (Nat.le_add_left _ _)))).mono
  · have l : g ≤ U 40 (g + g) := le_self_add.trans (le_upper_bound _ _)
    have l1 : U 1 g ≤ U 40 (g + g) := root_submonoid_le
    let e := (Fintype.equivFin σ).symm
    obtain ⟨E, _, _, n, x, T, a1, a2, a3, le_one_sub_inv_mul, i, h⟩ := lifted_constraint_subspace ids exi_145 s gt nb e
    obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := tendsto_of_flat_valuation_transfer cont_diff_and_polynomial_of_linear_generators h_arg_10645 (f := e ∘ T) (g := C (U 40 (g + g)) + U 40 (g + g)) i (s.1.trans (l.trans le_add_self))
    refine ⟨P, p1, p2, fun y m le => projection_eq_of_bracket_eq_zero y ?_⟩
    obtain ⟨F, _, _, φ, f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := exists_extension_matrix_data g
    choose y' hy using fun i => map_ring_bifiltration_exp_mul_exp _ (m (e i))
    refine (norm_bound_operator_action _ E _ (s.1.trans l) _ x T a1 a2 a3 le_one_sub_inv_mul F y' (f1.trans l1) (f2.trans l1) (h y le F φ y' (funext hy))).imp (fun a => ?_) fun a => ?_
    · have := FieldCoordinates_2.exceptional_mono_2 (le_self_add (b := U 40 (g + g))) (FieldCoordinates_2.NaturalScalarFamilyCondition.exceptional_map φ a)
      rwa [show φ ∘ y' ∘ T = y ∘ e ∘ T from funext fun i => hy (T i)] at this
    · have := lie_bracket_matrix_intertwine (y' (T 0)) (C (U 40 (g + g)) + U 40 (g + g)) (l.trans le_add_self) ((a _).trans (Nat.cast_le.2 le_self_add))
      rwa [hy] at this
end UniformPoints_1.FiniteFieldIndexing.Y
