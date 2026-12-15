import P.IsComputable_M56867
import P.EffectiveFaltingsCosetBoundHolds_M40077

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith.E w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.Variants_1.residue_model_polynomial_vector_condition.AlgebraicComputation

namespace computable_map_condition

theorem computation_majorant_monotone : Monotone size_bound_1 := fun _ _ h => ack_le_ack (by omega) (by omega)

theorem field_computation_bound_le_majorant (b : ℕ) : field_computation_bound_1 b ≤ size_bound_1 b := ack_le_ack (by omega) le_rfl

end computable_map_condition

open computable_map_condition in
theorem computable_map_of_computation_bound : computable_field_condition → computable_map_condition := by
  intro weak
  obtain ⟨h₀, hc⟩ := section_field_1 constantZero_1 blockSize_1 zero_family_admissible block_size_spec
  have hA := iterated_jump_le_ackermann
  generalize baseBound_1 constantZero_1 blockSize_1 = G at h₀ hc hA
  have stable_lift_resolution_of_section_frames : StableLiftFamily (jump_1^[4] G) SmoothCenterResolutionWithNormalizedGap := fun _ h => minpoly_bound_of_polynomial_bound effective_faltings_coset_bound_holds_1 _ _ ⟨h₀, h⟩ hc
  have exists_curve_derivation_bound := stable_lift_fourfold_jump bound_index polynomial_lifting_principles (h₀.prime_power_window_iterate_jump_1 4) (stable_lift_iterate_one stable_lift_resolution_of_section_frames)
  have h₈ := (h₀.prime_power_window_iterate_jump_1 4).prime_power_window_iterate_jump_1 4
  obtain ⟨hC, hle, -⟩ := adjoin_height_bounds.exists_uniform_bound_of_induction polynomial_lifting_principles.mono _ h₈
  refine ⟨⟨computation_majorant_monotone, fun b => (hC.2 b).trans (hA b)⟩, fun G' h => weak.2.2 G' fun b =>
    (field_computation_bound_le_majorant b).trans (h b), fun G' h => exists_curve_derivation_bound G' fun b => ((hle b).trans (hA b)).trans (h b),
    fun G' h => transfer_of_polynomial_solution bound_index polynomial_lifting_principles adjoin_height_bounds h₈ exists_curve_derivation_bound G' fun b => (hA b).trans (h b)⟩

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
