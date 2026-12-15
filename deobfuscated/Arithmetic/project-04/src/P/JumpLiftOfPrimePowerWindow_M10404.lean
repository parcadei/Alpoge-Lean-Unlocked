module
public import P.PairedCoordinateIndex_M97412
public import P.DerivationMinorTerm_M33750
public import P.StableLiftFamilySucc_M78429
public import P.EffectiveResolutionBounds_M80188

@[expose] public section

noncomputable section
namespace w_arith.V.SchemeSetting_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds ProperIntegralSchemeData

theorem jump_lift_of_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) : Lift G (jump_1 G) :=
  ⟨hG, fun b => by simpa using hG.iterate_pow_le_jump (i := 1) (by norm_num) b⟩

theorem jump_polynomial_and_field_bounds (generator : field_extension_height_condition)
    (comparison : intermediate_field_height_bound_of_lift) {G : ℕ → ℕ} (hG : Num_100 G) :
    exceptional_generator_arithmetic_bounds (jump_1 G) ∧ intermediate_field_height_bound_4 (jump_1 G) := by
  have gb := hG.stable_lift_family_succ 0 fun _ h => generator _ _ h
  have bounded_weighted_family_estimate := hG.stable_lift_family_succ 1 fun _ h => comparison _ _ h (gb.at hG 1)
  have top : ∀ b, (jump_1 G)^[99 ^ 0] b ≤ jump_1 G b := fun b => by
    rw [pow_zero, Function.iterate_one]
  exact ⟨(gb.next hG) _ top, (bounded_weighted_family_estimate.next hG) _ top⟩

theorem effective_height_reduction (generator : field_extension_height_condition) (comparison : intermediate_field_height_bound_of_lift)
    (norm_convexity : intermediate_field_condition_26) (bound : number_field_extension_condition_9) (exists_curve_derivation_bound : chart_fiber_iff_formal_series_relation)
    (wedge : intermediate_field_arithmetic_condition) (filtered_piece_le_homogeneous_image : number_field_extension_condition_11) (points : exists_residue_evaluation_alg_hom)
    (value : exists_integral_homogeneous_separator) (effective_form_bombieri_lang_height : bombieri_lang_height_conjecture) (computable_field_condition_holds : computable_field_condition)
    (computability_principle_1 : computable_field_condition_1) (weak : NumberFieldProjectiveHeights.derivation_valuation_condition) (height_bound_of_log_estimate : NumberFieldProjectiveHeights.weighted_order_bound) :
    number_field_extension_condition_7 := by
  obtain ⟨exists_simultaneous_valuation_decomposition, -, exists_ring_maps_with_nilpotent_images⟩ := computable_field_condition_holds
  obtain ⟨integral_and_residue_independent, -, residue_approximation_of_discrete_norm⟩ := computability_principle_1
  have hw := exists_simultaneous_valuation_decomposition.jump_1
  have hs := integral_and_residue_independent.jump_1
  obtain ⟨h_arg_5282, h_arg_14444⟩ := jump_polynomial_and_field_bounds generator comparison exists_simultaneous_valuation_decomposition
  obtain ⟨h_arg_9718, h_arg_192⟩ := jump_polynomial_and_field_bounds generator comparison integral_and_residue_independent
  have lw : Pol_100.EquivariantRadialContraction NumberFieldProjectiveHeights.weierstrass_scale := (exists_ring_maps_with_nilpotent_images _ fun b => by
    simpa [NumberFieldProjectiveHeights.weierstrass_scale] using exists_simultaneous_valuation_decomposition.iterate_pow_le_jump (i := 0) (by norm_num) b).stable_lift_resolution_of_section_frames.1
  have separating_coordinates_smul : Pol_100.EquivariantRadialContraction NumberFieldProjectiveHeights.height_growth_bound := (residue_approximation_of_discrete_norm _ fun b => by
    simpa [NumberFieldProjectiveHeights.height_growth_bound] using integral_and_residue_independent.iterate_pow_le_jump (i := 0) (by norm_num) b).weak.stable_lift_resolution_of_section_frames.1
  have f := norm_convexity exists_curve_derivation_bound wedge
  exact ⟨⟨effective_form_bombieri_lang_height _ height_bound_of_log_estimate.1,
      (bound filtered_piece_le_homogeneous_image points value f _ _ (jump_lift_of_prime_power_window hs) separating_coordinates_smul h_arg_9718 h_arg_192).1 height_bound_of_log_estimate.2.1⟩,
    effective_form_bombieri_lang_height _ weak.1,
    (bound filtered_piece_le_homogeneous_image points value f _ _ (jump_lift_of_prime_power_window hw) lw h_arg_5282 h_arg_14444).2 weak.2.1⟩

theorem computable_of_weak_bound (model : bombieri_lang_conjecture_4)
    (trdeg : bombieri_lang_conjecture_17) (prime_absolute_value_condition_1 : bombieri_lang_condition_4)
    (evaluation : bombieri_lang_conjecture_15) (reflected_polynomial_derivation_bound : regular_differential_of_det_expansions) (effective_form_bombieri_lang_height : bombieri_lang_height_conjecture)
    (computable_field_condition_holds : computable_field_condition) (weak : NumberFieldProjectiveHeights.derivation_valuation_condition) : bombieri_lang_uniformity_1 := by
  obtain ⟨exists_simultaneous_valuation_decomposition, -, exists_ring_maps_with_nilpotent_images⟩ := computable_field_condition_holds
  have hw := exists_simultaneous_valuation_decomposition.jump_1
  have stable_lift_resolution_of_section_frames := (exists_ring_maps_with_nilpotent_images _ fun b => by simpa using exists_simultaneous_valuation_decomposition.iterate_pow_le_jump (i := 0) (by norm_num) b).stable_lift_resolution_of_section_frames
  exact ⟨effective_form_bombieri_lang_height _ weak.1, model trdeg prime_absolute_value_condition_1 evaluation reflected_polynomial_derivation_bound _ _ (jump_lift_of_prime_power_window hw)
    stable_lift_resolution_of_section_frames.1 stable_lift_resolution_of_section_frames.2.2.2.2.2.2.2.1 stable_lift_resolution_of_section_frames.2.2.1 weak.2.2.2.1⟩

theorem ideal_bound_of_extension (sized : number_field_extension_bound) (encard_bounded_polynomial_pairs_le : exists_model_of_normal_crossings)
    (rank : number_field_intersection_condition_1) (h_arg_12997 : chart_localization_iff_formal_series_relation) (dense : exists_closed_specialization_in_open)
    (parameters : local_coordinates_span_differentials) (uniform_bombieri_lang_1 : intermediate_field_height_condition_7)
    (h : number_field_extension_condition_7) : arithmetic_scheme_condition :=
  uniform_bombieri_lang_1 (sized encard_bounded_polynomial_pairs_le rank h_arg_12997 dense parameters) _ h.1.2

theorem field_bound_of_computable (uniform_bombieri_lang_1 : uniform_bombieri_lang_conjecture)
    (h : bombieri_lang_uniformity_1) : bombieri_lang_conjecture_8 :=
  uniform_bombieri_lang_1 _ h.2

end w_arith.V.SchemeSetting_1
