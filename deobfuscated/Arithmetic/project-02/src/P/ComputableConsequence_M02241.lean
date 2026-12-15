import P.IsComputable_M56867
import P.BoundIndex_M76392
import P.PolynomialLiftingPrinciples_M69451

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

private theorem minpoly_condition_of_jump_le {G : ℕ → ℕ} (h : Num_100 G) (loc : StableLiftFamily G Local_1) (integral_field_realization_norm_of_coords : height_discriminant_specialization_criterion G)
    {G' : ℕ → ℕ} (hG : ∀ b, jump_1 G b ≤ G' b) : minimal_polynomial_growth_condition G' := by
  have k := AlgebraicComputation.bound_index
  have t := AlgebraicComputation.adjoin_height_bounds
  have up : ∀ {i : ℕ}, i ≤ 99 → ∀ b, G^[99 ^ i] b ≤ G' b := fun hi b =>
    (h.iterate_pow_le_jump hi b).trans (hG b)
  have reduction_lifts_iff_dvd_sub : StableLiftFamily G^[99 ^ 0] SmoothCenterResolutionWithNormalizedGap := fun _ h' => (loc _ h').1
  have fr := h.stable_lift_family_succ 0 fun _ h' => t.frames k.le _ _ h' (reduction_lifts_iff_dvd_sub.at h 0).2.2.1 (reduction_lifts_iff_dvd_sub.at h 0).2.2.2.1 integral_field_realization_norm_of_coords
  have finite_type_of_open_fiber_point := h.stable_lift_family_succ 1 fun _ h' => t.quot _ _ h' (reduction_lifts_iff_dvd_sub.at h 1).2.2.1 (fr.at h 1)
  have tm := h.stable_lift_family_succ 2 fun _ h' => t.valuation_monomial_lt_comparison _ _ h' (finite_type_of_open_fiber_point.at h 2)
  have admissible_weight_valuation_bound_1 := h.stable_lift_family_succ 1 fun _ h' => t.field _ _ h' (reduction_lifts_iff_dvd_sub.at h 1).1 (reduction_lifts_iff_dvd_sub.at h 1).2.2.2.2.2.2.2.2.1 (fr.at h 1)
  have exists_orbit_parameters := h.stable_lift_family_succ 2 fun _ h' => t.number_field_polynomial_condition_33 k.sum k.count _ _ h' (reduction_lifts_iff_dvd_sub.at h 2).1 (reduction_lifts_iff_dvd_sub.at h 2).2.2.2.2.2.2.2.1
    (reduction_lifts_iff_dvd_sub.at h 2).2.2.2.2.2.2.2.2.2 (admissible_weight_valuation_bound_1.at h 2)
  exact ⟨fr _ (up (by norm_num)), tm _ (up (by norm_num)), t.height_bound_of_error_estimate k.dual k.ext _ (exists_orbit_parameters _ (up (by norm_num)))⟩

theorem computable_consequence (h_arg_871 : is_computable) : computability_condition_19 := by
  intro A base G' hG'
  have ⟨hA, _, loc, _⟩ := base
  have integral_field_realization_norm_of_coords : height_discriminant_specialization_criterion (jump_1^[8] A) := h_arg_871 A base _ fun _ => le_rfl
  have hG : ∀ b, jump_1 (jump_1^[8] A) b ≤ G' b := fun b => by
    have := hG' b
    rwa [Function.iterate_succ_apply'] at this
  exact minpoly_condition_of_jump_le (hA.prime_power_window_iterate_jump_1 8) (stable_lift_iterate_jump_1 hA loc 8) integral_field_realization_norm_of_coords hG

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
