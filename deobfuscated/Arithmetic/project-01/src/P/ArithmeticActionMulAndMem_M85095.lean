import Mathlib
import P.DifferentialHeightData_M94773
import P.ExistsCommonPolynomialDenominator_M63649
import P.PolynomialContinuityConditionHolds_M11101
import P.PrescribedLocalFactors_M31547
import P.ReducedPeriodMatrixMonotone_M57080
import P.GermValueMul_M71076

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem arithmetic_action_mem_cone (hL2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 γ.1 τ ∈ exi_130 g := by
  obtain ⟨h₁, h₂, -, h₄⟩ := hL2 g
  rw [h₁]
  exact ((h₄ _ (h₂ γ).1).2 τ hτ).1

private theorem arithmetic_action_mul_and_mem (hL2 : nondegenerate_matrix_conditions) (δ γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (δ * γ).1 τ = arithmeticAction_1 δ.1 (arithmeticAction_1 γ.1 τ) := by
  obtain ⟨h₁, h₂, -, h₄⟩ := hL2 g
  have hmul : exists_derivation_over_algebraic_extension (δ * γ).1 = exists_derivation_over_algebraic_extension δ.1 * exists_derivation_over_algebraic_extension γ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h₁, h₁, h₁, hmul]
  exact ((h₄ _ (h₂ γ).1).2 τ hτ).2.2 _ (h₂ δ).1

private theorem inverse_arithmetic_action (hL2 : nondegenerate_matrix_conditions) (δ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 δ⁻¹.1 (arithmeticAction_1 δ.1 τ) = τ := by
  obtain ⟨h₁, -, h₃, -⟩ := hL2 g
  rw [← arithmetic_action_mul_and_mem hL2 _ _ hτ, inv_mul_cancel, h₁]
  have bounded_field_representation_one : exists_derivation_over_algebraic_extension (1 : GermExpressionBound g).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [bounded_field_representation_one]
  exact (h₃ τ).1

private theorem theta_sequence_equivariance (hL2 : nondegenerate_matrix_conditions) (group_module_condition_3 : continuous_polynomial_condition_36) {𝔩 : Lie g} {τ₀ : WittCoordinateLift g} (hN : lie_subspace_compatible 𝔩 τ₀)
    (γ : GermExpressionBound g) : ∃ h_arg_6425 : Lie g, lie_subspace_compatible h_arg_6425 (arithmeticAction_1 γ.1 τ₀) ∧ arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ = analytic_sequence_of_auxiliary_hypotheses h_arg_6425 (arithmeticAction_1 γ.1 τ₀) := by
  obtain ⟨h₁, h₂, -, -⟩ := hL2 g
  have hα := (h₂ γ).1
  obtain ⟨h_arg_6425, hC⟩ := (group_module_condition_3 g _ hα).1 𝔩
  have h := ((group_module_condition_3 g _ hα).2.2 𝔩 h_arg_6425 hC).2.2 τ₀ hN.1
  have hact : arithmeticAction_1 γ.1 = upper_half_plane_action (exists_derivation_over_algebraic_extension γ.1) := funext (h₁ γ.1)
  exact ⟨h_arg_6425, hact ▸ h.1 hN, hact ▸ h.2.2.2.1⟩

private theorem finite_perturbed_intersection (hL2 : nondegenerate_matrix_conditions) (h_loc_2888 : LieComparisonWitness) (hW : multivariate_polynomial_data_condition) {𝔩 : Lie g} {τ₀ : WittCoordinateLift g}
    (hN : lie_subspace_compatible 𝔩 τ₀) (K : Set (WittCoordinateLift g)) (hK : K ⊆ exi_130 g) (hKc : IsCompact K) :
    (perturbed_intersection_bound (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) K).Finite := by
  obtain ⟨c, G, hc, hG⟩ := (h_loc_2888 g).2.2.2.1 K hK hKc
  have hF := hW g c 𝔩 τ₀ hc hN
  refine (G.finite_toSet.biUnion fun δ _ => hF.image fun Z => arithmeticAction_1 δ⁻¹.1 '' Z).subset ?_
  rintro Z ⟨⟨γ, rfl⟩, κ, h_arg_7091, h_mem_1116⟩
  obtain ⟨δ, h_le_337, hδ⟩ := hG κ h_mem_1116
  have hcomp : arithmeticAction_1 δ.1 '' (arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) = arithmeticAction_1 (δ * γ).1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ := by
    rw [Set.image_image]
    exact Set.image_congr fun τ hτ => (arithmetic_action_mul_and_mem hL2 δ γ hτ.1).symm
  have h_loc_10644 : arithmeticAction_1 δ.1 '' (arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) ∈ perturbed_intersection_bound (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) {τ | Med_100 c τ} :=
    ⟨⟨δ * γ, hcomp⟩, arithmeticAction_1 δ.1 κ, Set.mem_image_of_mem _ h_arg_7091, hδ⟩
  have hlo_120 : arithmeticAction_1 δ⁻¹.1 '' (arithmeticAction_1 δ.1 '' (arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)) = arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ := by
    rw [Set.image_image]
    conv_rhs => rw [← Set.image_id (arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)]
    refine Set.image_congr ?_
    rintro σ ⟨τ, hτ, rfl⟩
    exact inverse_arithmetic_action hL2 δ (arithmetic_action_mem_cone hL2 γ hτ.1)
  exact Set.mem_biUnion (Finset.mem_coe.2 h_le_337) ⟨_, h_loc_10644, hlo_120⟩

theorem polynomial_elimination_of_matrix_data : mv_polynomial_elimination_property := by
  have hL2 := nondegenerate_matrix_conditions_hold
  have polynomial_continuity_10 := polynomial_continuity_condition_holds_3
  have group_module_condition_3 := continuous_polynomial_condition_holds_1
  have h_loc_2888 := lie_comparison_witness
  have hW := multivariate_polynomial_condition_holds_4
  intro g 𝔩 τ₀ hN
  refine ⟨finite_perturbed_intersection hL2 h_loc_2888 hW hN, fun Γ => ?_⟩
  have extended_function_family : ∀ (O K : Set (WittCoordinateLift g)), IsCompact K → K ⊆ exi_130 g → O ∩ exi_130 g ⊆ K →
      ∃ 𝒳 : Set (Set (WittCoordinateLift g)), 𝒳.Finite ∧ (∀ Z ∈ 𝒳, ∃ γ ∈ Γ, Z = arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) ∧
        O ∩ mem_of_iterate_smul_relation Γ (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) ⊆ ⋃₀ 𝒳 := by
    intro O K hKc hKs h_loc_10103
    refine ⟨{Z ∈ perturbed_intersection_bound (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) K | ∃ γ ∈ Γ, Z = arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀},
      (finite_perturbed_intersection hL2 h_loc_2888 hW hN K hKs hKc).subset fun Z int_109 => int_109.1, fun Z int_109 => int_109.2, ?_⟩
    rintro σ ⟨h_mem_537, γ, hγ, τ, hτ, rfl⟩
    have hs : arithmeticAction_1 γ.1 τ ∈ exi_130 g := arithmetic_action_mem_cone hL2 γ hτ.1
    exact ⟨arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, ⟨⟨⟨γ, rfl⟩, arithmeticAction_1 γ.1 τ, Set.mem_image_of_mem _ hτ, h_loc_10103 ⟨h_mem_537, hs⟩⟩,
      γ, hγ, rfl⟩, Set.mem_image_of_mem _ hτ⟩
  refine ⟨fun τ hτ nonvanishing_on_closed_ball_of_frequently => ?_, fun h_arg_6425 τ' hN' hsub => ?_⟩
  · obtain ⟨O, K, hO, h_loc_25075, hKc, hKs, h_loc_10103⟩ := (h_loc_2888 g).2.2.2.2 τ hτ
    obtain ⟨𝒳, h_arg_4185, int_109, hcov⟩ := extended_function_family O K hKc hKs h_loc_10103
    have h_loc_19099 : τ ∈ closure (⋃₀ 𝒳) := closure_mono hcov (hO.inter_closure ⟨h_loc_25075, nonvanishing_on_closed_ball_of_frequently⟩)
    rw [h_arg_4185.closure_sUnion, Set.mem_iUnion₂] at h_loc_19099
    obtain ⟨Z, h_arg_14396, h_mem_1241⟩ := h_loc_19099
    obtain ⟨γ, hγ, rfl⟩ := int_109 Z h_arg_14396
    obtain ⟨h_arg_12148, h_loc_21775, heq⟩ := theta_sequence_equivariance hL2 group_module_condition_3 hN γ
    rw [heq] at h_mem_1241
    have hmem := (polynomial_continuity_10 g h_arg_12148 _ h_loc_21775).2.2.1 τ hτ h_mem_1241
    rw [← heq] at hmem
    obtain ⟨τ'', h_loc_20515, rfl⟩ := hmem
    exact ⟨γ, hγ, τ'', h_loc_20515, rfl⟩
  · obtain ⟨O, K, hO, h_loc_25075, hKc, hKs, h_loc_10103⟩ := (h_loc_2888 g).2.2.2.2 τ' hN'.1
    obtain ⟨𝒳, h_arg_4185, int_109, hcov⟩ := extended_function_family O K hKc hKs h_loc_10103
    have hws : ∀ Z ∈ 𝒳, ∃ h_arg_12148 τ'', lie_subspace_compatible h_arg_12148 τ'' ∧ Z = analytic_sequence_of_auxiliary_hypotheses h_arg_12148 τ'' := by
      intro Z h_arg_14396
      obtain ⟨γ, -, rfl⟩ := int_109 Z h_arg_14396
      obtain ⟨h_arg_12148, h_loc_21775, heq⟩ := theta_sequence_equivariance hL2 group_module_condition_3 hN γ
      exact ⟨h_arg_12148, _, h_loc_21775, heq⟩
    obtain ⟨Z, h_arg_14396, h_loc_16375⟩ := (polynomial_continuity_10 g h_arg_6425 τ' hN').2.2.2.2 O 𝒳 hO h_loc_25075 h_arg_4185 hws
      fun σ hσ => hcov ⟨hσ.1, hsub hσ.2⟩
    obtain ⟨γ, hγ, rfl⟩ := int_109 Z h_arg_14396
    exact ⟨γ, hγ, h_loc_16375⟩

end SiegelGeometry
