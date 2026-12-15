module
public import P.IsComputable_M56867
public import P.LiftOfIterateBound_M84803

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.Bounded_1.ExplicitInequalities_1 is_field_condition

theorem computable_of_family (all : computability_condition_19) (lang : computable_family_condition) : recursive_predicate_condition := by
  intro A hA G' hG'
  have weak : EffectiveResolutionBounds (jump_1^[8] A) := hA.2.1 _ fun b => by simpa using hA.1.iterate_jump_le_add 0 8 b
  have sections : Lang_1.prime_power_specialization_condition (jump_1^[9] A) :=
    number_field_extension_condition_holds_2 _ _ (lift_of_iterate_bound hA.1 8 fun _ => le_rfl) weak.stable_lift_resolution_of_section_frames.1 weak.stable_lift_resolution_of_section_frames.2.2.2.2.2.2.2.1
      weak.finite_tuple_height
  have height_bound_of_error_estimate : degree_height_condition_1 (jump_1^[9] A) (jump_1^[9] A) := (all A hA _ fun _ => le_rfl).2.2
  exact lang _ _ (lift_of_iterate_bound hA.1 9 hG') sections height_bound_of_error_estimate

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
