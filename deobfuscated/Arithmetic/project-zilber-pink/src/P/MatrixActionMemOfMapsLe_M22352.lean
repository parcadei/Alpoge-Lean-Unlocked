import Mathlib
import P.EventuallyAndOfFieldExtensions_M17692
import P.SignedLevelActionGrowthBounds_M80857
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.DifferentialMatrices

variable {g : ℕ}

private theorem germ_value_mul (A B : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (A * B) = exists_derivation_over_algebraic_extension A * exists_derivation_over_algebraic_extension B :=
  show (A * B).map (Int.castRingHom ℚ) = A.map (Int.castRingHom ℚ) * B.map (Int.castRingHom ℚ) from
    Matrix.map_mul

private theorem matrix_action_mem_of_maps_le (hL : nondegenerate_matrix_conditions) (δ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) : arithmeticAction_1 δ.1 τ ∈ exi_130 g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).1

private theorem matrix_action_comp_1 (hL : nondegenerate_matrix_conditions) (δ ε : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 ε.1 (arithmeticAction_1 δ.1 τ) = arithmeticAction_1 (ε * δ).1 τ := by
  rw [(hL g).1 δ.1, (hL g).1 ε.1, (hL g).1 (ε * δ).1,
    ← (((hL g).2.2.2 _ ((hL g).2.1 δ).1).2 τ hτ).2.2 _ ((hL g).2.1 ε).1]
  exact congrArg (fun α => upper_half_plane_action α τ) (germ_value_mul ε.1 δ.1).symm

private theorem inverse_arithmetic_action (hL : nondegenerate_matrix_conditions) (δ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 δ⁻¹.1 (arithmeticAction_1 δ.1 τ) = τ := by
  rw [matrix_action_comp_1 hL δ δ⁻¹ hτ, inv_mul_cancel, (hL g).1]
  have h1 : exists_derivation_over_algebraic_extension ((1 : GermExpressionBound g).1) = 1 :=
    show (1 : upper_half_plane_relation g ℤ).map (Int.castRingHom ℚ) = 1 from Matrix.map_one _ (map_zero _) (map_one _)
  rw [h1]
  exact ((hL g).2.2.1 τ).1

private theorem arithmetic_action_inv_cancel (hL : nondegenerate_matrix_conditions) (δ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 δ.1 (arithmeticAction_1 δ⁻¹.1 τ) = τ := by
  simpa using inverse_arithmetic_action hL δ⁻¹ hτ

private theorem arithmetic_action_image_subset_cone (hL : nondegenerate_matrix_conditions) (δ : GermExpressionBound g) {S : Set (WittCoordinateLift g)} (hS : S ⊆ exi_130 g) :
    arithmeticAction_1 δ.1 '' S ⊆ exi_130 g := by
  rintro _ ⟨σ, hσ, rfl⟩
  exact matrix_action_mem_of_maps_le hL δ (hS hσ)

private theorem inv_action_image_action_image (hL : nondegenerate_matrix_conditions) (δ : GermExpressionBound g) {S : Set (WittCoordinateLift g)} (hS : S ⊆ exi_130 g) :
    arithmeticAction_1 δ⁻¹.1 '' (arithmeticAction_1 δ.1 '' S) = S := by
  ext τ
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    rwa [inverse_arithmetic_action hL δ (hS hσ)]
  · intro hτ
    exact ⟨_, ⟨τ, hτ, rfl⟩, inverse_arithmetic_action hL δ (hS hτ)⟩

private theorem arithmetic_action_image_inv (hL : nondegenerate_matrix_conditions) (δ : GermExpressionBound g) {S : Set (WittCoordinateLift g)} (hS : S ⊆ exi_130 g) :
    arithmeticAction_1 δ.1 '' (arithmeticAction_1 δ⁻¹.1 '' S) = S := by
  simpa using inv_action_image_action_image hL δ⁻¹ hS

private theorem closed_subset_cone {𝓕 : Set (WittCoordinateLift g → ℂ)} {W : Set (WittCoordinateLift g)} (h : Closed_1 𝓕 W) :
    W ⊆ exi_130 g := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

private theorem subset_polynomial_relation_cone (hL : nondegenerate_matrix_conditions) {Γ : Subgroup (GermExpressionBound g)} {S : Set (WittCoordinateLift g)} (h : dyadic_derivation_condition Γ S) :
    S ⊆ exi_130 g := by
  obtain ⟨𝔥, -, rfl⟩ := h
  rintro _ ⟨γ, -, τ, hτ, rfl⟩
  exact matrix_action_mem_of_maps_le hL γ hτ.1

section
variable {M : ℕ} (hL : nondegenerate_matrix_conditions)
  (hA : ∀ (γ : GermExpressionBound g) W, Closed_1 (level_function_space M) W → Closed_1 (level_function_space M) (arithmeticAction_1 γ.1 '' W))
include hL hA

private theorem matrix_domain_condition_image (δ : GermExpressionBound g) {W : Set (WittCoordinateLift g)} (hW : matrix_domain_condition (level_function_space M) W) :
    matrix_domain_condition (level_function_space M) (arithmeticAction_1 δ.1 '' W) := by
  obtain ⟨hc, eva_108, hirr⟩ := hW
  refine ⟨hA δ W hc, eva_108.image _, fun A B h_loc_13737 hBc hsub => ?_⟩
  have hWs := closed_subset_cone hc
  have hcov : W ⊆ arithmeticAction_1 δ⁻¹.1 '' A ∪ arithmeticAction_1 δ⁻¹.1 '' B := by
    intro τ hτ
    rcases hsub ⟨τ, hτ, rfl⟩ with h | h
    · exact Or.inl ⟨_, h, inverse_arithmetic_action hL δ (hWs hτ)⟩
    · exact Or.inr ⟨_, h, inverse_arithmetic_action hL δ (hWs hτ)⟩
  rcases hirr _ _ (hA _ _ h_loc_13737) (hA _ _ hBc) hcov with h | h
  · left
    calc arithmeticAction_1 δ.1 '' W ⊆ arithmeticAction_1 δ.1 '' (arithmeticAction_1 δ⁻¹.1 '' A) := Set.image_mono h
      _ = A := arithmetic_action_image_inv hL δ (closed_subset_cone h_loc_13737)
  · right
    calc arithmeticAction_1 δ.1 '' W ⊆ arithmeticAction_1 δ.1 '' (arithmeticAction_1 δ⁻¹.1 '' B) := Set.image_mono h
      _ = B := arithmetic_action_image_inv hL δ (closed_subset_cone hBc)

private theorem arithmetic_action_preserves_interpolation (δ : GermExpressionBound g) {W : Set (WittCoordinateLift g)} (hW : W ⊆ exi_130 g) :
    exists_convex_interpolation_data (level_function_space M) W ⊆ exists_convex_interpolation_data (level_function_space M) (arithmeticAction_1 δ.1 '' W) := by
  rintro n ⟨c, hc, hsub⟩
  refine ⟨fun i => arithmeticAction_1 δ.1 '' c i, fun i j hij => ?_,
    fun i => ⟨matrix_domain_condition_image hL hA δ (hsub i).1, Set.image_mono (hsub i).2⟩⟩
  have h := hc hij
  have hs : ∀ k, c k ⊆ exi_130 g := fun k => (hsub k).2.trans hW
  show arithmeticAction_1 δ.1 '' c i < arithmeticAction_1 δ.1 '' c j
  refine lt_of_le_of_ne (Set.image_mono h.le) fun heq => h.ne ?_
  rw [← inv_action_image_action_image hL δ (hs i), heq, inv_action_image_action_image hL δ (hs j)]

private theorem dim_image_action (δ : GermExpressionBound g) {W : Set (WittCoordinateLift g)} (hW : W ⊆ exi_130 g) :
    dim (level_function_space M) (arithmeticAction_1 δ.1 '' W) = dim (level_function_space M) W := by
  unfold dim
  congr 1
  refine Set.Subset.antisymm ?_ (arithmetic_action_preserves_interpolation hL hA δ hW)
  calc exists_convex_interpolation_data (level_function_space M) (arithmeticAction_1 δ.1 '' W)
      ⊆ exists_convex_interpolation_data (level_function_space M) (arithmeticAction_1 δ⁻¹.1 '' (arithmeticAction_1 δ.1 '' W)) :=
        arithmetic_action_preserves_interpolation hL hA δ⁻¹ (arithmetic_action_image_subset_cone hL δ hW)
    _ = exists_convex_interpolation_data (level_function_space M) W := by rw [inv_action_image_action_image hL δ hW]

private theorem germ_expression_neighborhood_bound
    (hs : ∀ S, dyadic_derivation_condition (trace_span_of_paired_scalars g M) S → ∀ γ : GermExpressionBound g, dyadic_derivation_condition (trace_span_of_paired_scalars g M) (arithmeticAction_1 γ.1 '' S))
    (hl : ∀ p ∈ exi_130 g, IsLeast {S | dyadic_derivation_condition (trace_span_of_paired_scalars g M) S ∧ p ∈ S} (witt_lift_neighborhood M p))
    (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    dim (level_function_space M) (witt_lift_neighborhood M (arithmeticAction_1 γ.1 τ)) = dim (level_function_space M) (witt_lift_neighborhood M τ) := by
  have h1 := hl τ hτ
  have h2 := hl _ (matrix_action_mem_of_maps_le hL γ hτ)
  have heq : witt_lift_neighborhood M (arithmeticAction_1 γ.1 τ) = arithmeticAction_1 γ.1 '' witt_lift_neighborhood M τ := by
    refine Set.Subset.antisymm (h2.2 ⟨hs _ h1.1.1 γ, τ, h1.1.2, rfl⟩) ?_
    have hsub : witt_lift_neighborhood M τ ⊆ arithmeticAction_1 γ⁻¹.1 '' witt_lift_neighborhood M (arithmeticAction_1 γ.1 τ) :=
      h1.2 ⟨hs _ h2.1.1 γ⁻¹, _, h2.1.2, inverse_arithmetic_action hL γ hτ⟩
    calc arithmeticAction_1 γ.1 '' witt_lift_neighborhood M τ ⊆ arithmeticAction_1 γ.1 '' (arithmeticAction_1 γ⁻¹.1 '' witt_lift_neighborhood M (arithmeticAction_1 γ.1 τ)) := Set.image_mono hsub
      _ = witt_lift_neighborhood M (arithmeticAction_1 γ.1 τ) := arithmetic_action_image_inv hL γ (subset_polynomial_relation_cone hL h2.1.1)
  rw [heq, dim_image_action hL hA γ (subset_polynomial_relation_cone hL h1.1.1)]

end

end SiegelGeometry.DifferentialMatrices

open SiegelGeometry SiegelGeometry.DifferentialMatrices

theorem SiegelGeometry.DifferentialMatrices.adjoint_generators_of_polynomial_atlas : SiegelGeometry.nondegenerate_matrix_conditions → SiegelGeometry.continuous_polynomial_condition_36 → SiegelGeometry.binary_lie_comparison_property → SiegelGeometry.F.monomial_parameter_count_condition → SiegelGeometry.extension_polynomial_atlas_condition → SiegelGeometry.AdjointGeneratingTriple := by
  intro hL _ hA _ hT g M 𝒯 hl γ V p hV hp blo_104
  obtain ⟨-, -, -, -, nonvanishing_on_closed_ball_of_frequently, -⟩ := hA g M 𝒯 hl
  obtain ⟨-, hs, commuting_matrix_polynomial_relation⟩ := hT g M 𝒯 hl
  have h_loc_11777 := fun q hq => (commuting_matrix_polynomial_relation q hq).1
  obtain ⟨W', hW', h_arg_13619, h_arg_4670, hdim, h_loc_18270⟩ := blo_104
  have h_subset_16 : W' ⊆ exi_130 g := closed_subset_cone hW'.1
  have h_loc_1048 : dim (level_function_space M) (arithmeticAction_1 γ⁻¹.1 '' W') = dim (level_function_space M) W' := dim_image_action hL nonvanishing_on_closed_ball_of_frequently γ⁻¹ h_subset_16
  refine ⟨arithmeticAction_1 γ⁻¹.1 '' W', matrix_domain_condition_image hL nonvanishing_on_closed_ball_of_frequently γ⁻¹ hW', ⟨_, h_arg_13619, inverse_arithmetic_action hL γ hp⟩, ?_,
    hdim.trans_eq h_loc_1048.symm, ?_⟩
  · rintro _ ⟨τ', hτ', rfl⟩
    obtain ⟨v, wed_100, rfl⟩ := h_arg_4670 hτ'
    rwa [inverse_arithmetic_action hL γ (hV wed_100)]
  · rintro _ ⟨τ', hτ', rfl⟩
    have hτ := matrix_action_mem_of_maps_le hL γ⁻¹ (h_subset_16 hτ')
    calc dim (level_function_space M) (witt_lift_neighborhood M (arithmeticAction_1 γ⁻¹.1 τ')) = dim (level_function_space M) (witt_lift_neighborhood M τ') := by
          rw [← germ_expression_neighborhood_bound hL nonvanishing_on_closed_ball_of_frequently hs h_loc_11777 γ hτ, arithmetic_action_inv_cancel hL γ (h_subset_16 hτ')]
      _ ≤ dim (level_function_space M) (witt_lift_neighborhood M (arithmeticAction_1 γ.1 p)) + dim (level_function_space M) W' := h_loc_18270 τ' hτ'
      _ = dim (level_function_space M) (witt_lift_neighborhood M p) + dim (level_function_space M) (arithmeticAction_1 γ⁻¹.1 '' W') := by
          rw [germ_expression_neighborhood_bound hL nonvanishing_on_closed_ball_of_frequently hs h_loc_11777 γ hp, h_loc_1048]
