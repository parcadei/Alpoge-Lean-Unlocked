import Mathlib
import P.DifferentialHeightData_M94773
import P.ExistsCommonPolynomialDenominator_M63649
import P.PolynomialContinuityConditionHolds_M11101
import P.PrescribedLocalFactors_M31547
import P.ReducedPeriodMatrixMonotone_M57080
import P.ArithmeticActionMulAndMem_M85095

set_option autoImplicit false
namespace SiegelGeometry

variable {g : ℕ}

private lemma germ_value_mul (a b : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (a * b) = exists_derivation_over_algebraic_extension a * exists_derivation_over_algebraic_extension b :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma extension_map_one : exists_derivation_over_algebraic_extension (1 : upper_half_plane_relation g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma matrix_mul_action_eq_comp_apply (hL2 : nondegenerate_matrix_conditions) (γ δ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 γ.1 (arithmeticAction_1 δ.1 τ) = arithmeticAction_1 (γ * δ).1 τ := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  simp only [h1]
  rw [show ((γ * δ : GermExpressionBound g) : upper_half_plane_relation g ℤ) = γ.1 * δ.1 from rfl, germ_value_mul]
  exact (((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1).symm

private lemma arithmetic_action_one_apply_1 (hL2 : nondegenerate_matrix_conditions) (τ : WittCoordinateLift g) : arithmeticAction_1 (1 : GermExpressionBound g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  rw [h1, show ((1 : GermExpressionBound g) : upper_half_plane_relation g ℤ) = 1 from rfl, extension_map_one]
  exact (h3 τ).1

private lemma inverse_arithmetic_action (hL2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (γ⁻¹).1 (arithmeticAction_1 γ.1 τ) = τ := by
  rw [matrix_mul_action_eq_comp_apply hL2 _ _ hτ, inv_mul_cancel, arithmetic_action_one_apply_1 hL2]

private lemma arithmetic_action_inv_cancel (hL2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 γ.1 (arithmeticAction_1 (γ⁻¹).1 τ) = τ := by
  rw [matrix_mul_action_eq_comp_apply hL2 _ _ hτ, mul_inv_cancel, arithmetic_action_one_apply_1 hL2]

theorem arithmetic_action_image_analytic_locus : exists_general_position_point_in_open := by
  intro g 𝔩 τ₀ O hN hO ⟨τ₁, h_arg_10541, h_arg_8885⟩
  have hL2 := nondegenerate_matrix_conditions_hold
  obtain ⟨h_arg_9533, h_arg_8274, -, hsub, -⟩ := polynomial_continuity_condition_holds_3 g 𝔩 τ₀ hN
  have h_loc_5323 : ∀ γ : GermExpressionBound g, ∃ h_arg_6425 τ', lie_subspace_compatible h_arg_6425 τ' ∧ arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ = analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ' ∧
      dyadic_quadratic_valuation_bound h_arg_6425 τ' = dyadic_quadratic_valuation_bound 𝔩 τ₀ := by
    intro γ
    obtain ⟨h1, h2, -, -⟩ := hL2 g
    obtain ⟨hcj, -, hcon⟩ := continuous_polynomial_condition_holds_1 g _ (h2 γ).1
    obtain ⟨h_arg_6425, h_arg_7765⟩ := hcj 𝔩
    obtain ⟨-, -, h_mem_588⟩ := hcon 𝔩 h_arg_6425 h_arg_7765
    obtain ⟨h_loc_12790, -, -, h_loc_2541, h_le_3771⟩ := h_mem_588 τ₀ hN.1
    refine ⟨h_arg_6425, _, h_loc_12790 hN, ?_, h_le_3771⟩
    rw [← h_loc_2541]
    exact Set.image_congr fun τ _ => h1 _ _
  have h_loc_10485 : ∀ γ : GermExpressionBound g, analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ⊆ arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ → arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ = analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ := by
    intro γ hXZ
    obtain ⟨h_arg_6425, τ', hN', int_109, h_le_3771⟩ := h_loc_5323 γ
    rw [int_109] at hXZ ⊢
    obtain ⟨-, h_arg_7126, -, -, -⟩ := polynomial_continuity_condition_holds_3 g h_arg_6425 τ' hN'
    obtain ⟨h_arg_8077, h_loc_573, h_loc_18453⟩ := h_arg_7126 τ₀ (hXZ h_arg_9533)
    rw [← h_loc_573] at hXZ ⊢
    exact (((hsub h_arg_6425 h_arg_8077).2 hXZ).2 (by rw [h_loc_18453, h_le_3771])).symm
  obtain ⟨O₁, K, h_loc_11790, h_arg_3368, hK, hKs, h_arg_4761⟩ := (lie_comparison_witness g).2.2.2.2 τ₁ h_arg_8885.1
  have hfin : (perturbed_intersection_bound (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) K).Finite := (polynomial_elimination_of_matrix_data g 𝔩 τ₀ hN).1 K hKs hK
  set 𝒳 : Set (Set (WittCoordinateLift g)) := {Z ∈ perturbed_intersection_bound (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) K | Z ≠ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀}
  have h_finite_123 : 𝒳.Finite := hfin.subset fun Z int_109 => int_109.1
  have h_exists_89 : ∀ Z ∈ 𝒳, ∃ h_arg_6425 τ', lie_subspace_compatible h_arg_6425 τ' ∧ Z = analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ' := by
    rintro Z ⟨⟨⟨γ, rfl⟩, -⟩, -⟩
    obtain ⟨h_arg_6425, τ', hN', int_109, -⟩ := h_loc_5323 γ
    exact ⟨h_arg_6425, τ', hN', int_109⟩
  obtain ⟨hN₁, h_mem_1803, -⟩ := h_arg_8274 τ₁ h_arg_8885
  have hτ₂ : ∃ τ₂ ∈ O ∩ O₁ ∩ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, τ₂ ∉ ⋃₀ 𝒳 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨-, -, -, -, hcov⟩ := polynomial_continuity_condition_holds_3 g 𝔩 τ₁ hN₁
    obtain ⟨Z, h_arg_14396, hXZ⟩ := hcov (O ∩ O₁) 𝒳 (hO.inter h_loc_11790) ⟨h_arg_10541, h_arg_3368⟩ h_finite_123 h_exists_89
      (by rw [h_mem_1803]; exact hcon)
    rw [h_mem_1803] at hXZ
    obtain ⟨⟨⟨γ, rfl⟩, -⟩, eva_108⟩ := h_arg_14396
    exact eva_108 (h_loc_10485 γ hXZ)
  obtain ⟨τ₂, ⟨⟨h_arg_686, h_arg_9561⟩, h_arg_5480⟩, h_arg_14667⟩ := hτ₂
  have hclosed : ∀ τ ∈ exi_130 g, τ ∈ closure (⋃₀ 𝒳) → τ ∈ ⋃₀ 𝒳 := by
    intro τ h_mem_2368 h_loc_6168
    rw [h_finite_123.closure_sUnion, Set.mem_iUnion₂] at h_loc_6168
    obtain ⟨Z, int_109, h_mem_1241⟩ := h_loc_6168
    obtain ⟨h_arg_6425, τ', hN', rfl⟩ := h_exists_89 Z int_109
    exact ⟨_, int_109, (polynomial_continuity_condition_holds_3 g h_arg_6425 τ' hN').2.2.1 τ h_mem_2368 h_mem_1241⟩
  refine ⟨O ∩ O₁ ∩ (closure (⋃₀ 𝒳))ᶜ, fun τ h => h.1.1,
    (hO.inter h_loc_11790).inter isClosed_closure.isOpen_compl,
    ⟨τ₂, ⟨⟨h_arg_686, h_arg_9561⟩, fun hc => h_arg_14667 (hclosed τ₂ h_arg_5480.1 hc)⟩, h_arg_5480⟩, ?_⟩
  rintro τ ⟨⟨⟨-, h_arg_5448⟩, h_loc_6168⟩, h_loc_22393⟩ γ h_loc_7053
  have h_mem_2368 : τ ∈ exi_130 g := h_loc_22393.1
  have hinv : arithmeticAction_1 (γ⁻¹).1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ = analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ := by
    by_contra eva_108
    have h_mem_1241 : τ ∈ arithmeticAction_1 (γ⁻¹).1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ := ⟨_, h_loc_7053, inverse_arithmetic_action hL2 γ h_mem_2368⟩
    exact h_loc_6168 (subset_closure ⟨_, ⟨⟨⟨γ⁻¹, rfl⟩, τ, h_mem_1241, h_arg_4761 ⟨h_arg_5448, h_mem_2368⟩⟩, eva_108⟩, h_mem_1241⟩)
  calc arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ = arithmeticAction_1 γ.1 '' (arithmeticAction_1 (γ⁻¹).1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) := by rw [hinv]
    _ = analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ := by
      rw [Set.image_image]
      exact (Set.image_congr fun x hx => arithmetic_action_inv_cancel hL2 γ hx.1).trans                           (Set.image_id _)

end SiegelGeometry
