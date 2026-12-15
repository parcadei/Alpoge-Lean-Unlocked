import P.PrimeResidueOfResidueMeasure_M44110

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.NonnegativeRealBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel

theorem real_comparison_theorem : residue_class_transfer_of_residue_measure := by
  intro _ _ hT
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := hT S Z _ y e p m h
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  have h1 := hq P hP h_loc_24806 E hE
  have hm : (S.ζ P E a).mul_volume_ball_le_lintegral_of_circle_average = 0 := (S.moment_bounds_of_normalization P hP).mean E a hE.1
  have hc : (S.ζ P E a).exists_maximal_ideal_of_valuation = S.ζ P E a := by
    simp only [Mri_100.exists_maximal_ideal_of_valuation, hm, neg_zero, Mri_100.scalar_action_zero]
  dsimp only at h1 ⊢
  rwa [hc] at h1

theorem real_bound_theorem : prime_modulus_of_residue_measure := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hComp, -, -,
      -⟩ := hV
  intro A d n S σ _ _ τ _ _ i Z a y e p m h ha
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  have hle_121 := hComp _ Z E p hE i
  have h1 := hq P hP h_loc_24806 (E ∘ i) hle_121
  dsimp only at h1 ⊢
  rwa [(S.moment_bounds_of_normalization P hP).sub E i a hE.1 ha]

theorem nonnegative_real_inequality : modular_growth_of_residue_measure := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m ξ h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  have h1 := hq P hP h_loc_24806 E hE
  dsimp only at h1 ⊢
  rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, (S.moment_bounds_of_normalization P hP).smul E ξ a hE.1, MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left h1 ξ.coe_nonneg

theorem real_estimate_theorem : modular_bound_of_residue_measure := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP h_loc_24806 E hE => ?_⟩
  have h1 := hq P hP h_loc_24806 E hE
  have h2 := S.mab_100 P hP E a hE.1
  dsimp only at h1 ⊢
  calc dist (A.map_105 P y) (S.ζ' P E a)
      ≤ dist (A.map_105 P y) (S.ζ P E a) + dist (S.ζ P E a) (S.ζ' P E a) := dist_triangle _ _ _
    _ ≤ e + S.residue_coordinate_1 * ∑ x, (a x : ℝ) := by rw [dist_comm (S.ζ P E a)]; linarith

end w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.NonnegativeRealBounds
