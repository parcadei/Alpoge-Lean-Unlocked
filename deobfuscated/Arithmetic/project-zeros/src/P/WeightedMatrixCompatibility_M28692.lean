module

public import P.DistLeOfRareResidueError_M97387
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.NormalizeEqSelfOfZero_M27767
public import P.WeightedMatrixConditionResidue_M82141

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantResidueModel.GaloisExtensionBounds
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L}
  (S : EquivariantResidueModel h c p)

theorem weighted_matrix_compatibility_2 {u u' u'' α β β' : h.W.M.F} (hu : Quantitative_1.satisfies_masked_bounds h u) (hu' : Quantitative_1.satisfies_masked_bounds h u')
    (hu'' : Quantitative_1.satisfies_masked_bounds h u'') (h_loc_339 : Mri_100.compatible_ring_filtrations u u') (h_arg_14102 : Mri_100.compatible_ring_filtrations u u'') (hα : Mri_100.weighted_witt_matrix_condition u u' α)
    (hβ' : Mri_100.weighted_witt_matrix_condition u u' β') (hβ : Mri_100.weighted_witt_matrix_condition u u'' β) {o : ℝ} (hd : dist (β ⊞₂ u) (β' ⊞₂ u) ≤ o) :
    matrix_family_bilinear_form (S.dist_le_of_rare_residue_error α) (S.dist_le_of_rare_residue_error β) ≤ matrix_family_bilinear_form (S.dist_le_of_rare_residue_error α) (S.dist_le_of_rare_residue_error β') + isi_100 α * o := by
  obtain ⟨-, -, hb⟩ := GlobalMeasure_1.weighted_matrix_condition_residue_1 S hu hu'' h_arg_14102 hβ
  obtain ⟨h_le_1138, -, hb'⟩ := GlobalMeasure_1.weighted_matrix_condition_residue_1 S hu hu' h_loc_339 hβ'
  obtain ⟨hka, -, -⟩ := GlobalMeasure_1.weighted_matrix_condition_residue_1 S hu hu' h_loc_339 hα
  have hr' := GlobalMeasure_1.masked_pair_compatibility S hu hu' h_loc_339
  have hd' : dist (S.dist_le_of_rare_residue_error (β ⊞₂ u)) (S.dist_le_of_rare_residue_error (β' ⊞₂ u)) ≤ o := (GradedCoefficientSystem.dist_residue_map_le_1 S.res _ _).trans hd
  rw [hb, hb'] at hd'
  have h1 : matrix_family_bilinear_form (S.dist_le_of_rare_residue_error β ⊞₂ S.dist_le_of_rare_residue_error u) (S.dist_le_of_rare_residue_error α) - matrix_family_bilinear_form (S.dist_le_of_rare_residue_error β' ⊞₂ S.dist_le_of_rare_residue_error u) (S.dist_le_of_rare_residue_error α) ≤
      dist (S.dist_le_of_rare_residue_error β ⊞₂ S.dist_le_of_rare_residue_error u) (S.dist_le_of_rare_residue_error β' ⊞₂ S.dist_le_of_rare_residue_error u) * isi_100 (S.dist_le_of_rare_residue_error α) :=
    com_125.pairing_sub_le_dist_mul_norm (S.dist_le_of_rare_residue_error β ⊞₂ S.dist_le_of_rare_residue_error u) (S.dist_le_of_rare_residue_error β' ⊞₂ S.dist_le_of_rare_residue_error u) (S.dist_le_of_rare_residue_error α)
  have hn : isi_100 (S.dist_le_of_rare_residue_error α) = isi_100 α := (GradedCoefficientSystem.residue_map_preserves_invariants S.res α).2
  have h2 : matrix_family_bilinear_form (S.dist_le_of_rare_residue_error α) (S.dist_le_of_rare_residue_error β' ⊞₂ S.dist_le_of_rare_residue_error u) = matrix_family_bilinear_form (S.dist_le_of_rare_residue_error α) (S.dist_le_of_rare_residue_error β') + matrix_family_bilinear_form (S.dist_le_of_rare_residue_error α) (S.dist_le_of_rare_residue_error u) :=
    hr'.pairing_box_add_of_opposite h_le_1138 hka
  have h3 : matrix_family_bilinear_form (S.dist_le_of_rare_residue_error α) (S.dist_le_of_rare_residue_error β) + matrix_family_bilinear_form (S.dist_le_of_rare_residue_error α) (S.dist_le_of_rare_residue_error u) ≤ matrix_family_bilinear_form (S.dist_le_of_rare_residue_error α) (S.dist_le_of_rare_residue_error β ⊞₂ S.dist_le_of_rare_residue_error u) :=
    MetricCone.pairing_box_add_of_opposite (S.dist_le_of_rare_residue_error α) (S.dist_le_of_rare_residue_error β) (S.dist_le_of_rare_residue_error u)
  have h4 : dist (S.dist_le_of_rare_residue_error β ⊞₂ S.dist_le_of_rare_residue_error u) (S.dist_le_of_rare_residue_error β' ⊞₂ S.dist_le_of_rare_residue_error u) * isi_100 α ≤ o * isi_100 α :=
    mul_le_mul_of_nonneg_right hd' (matrix_norm_nonneg α)
  rw [matrix_family_pairing_comm (S.dist_le_of_rare_residue_error β ⊞₂ S.dist_le_of_rare_residue_error u), matrix_family_pairing_comm (S.dist_le_of_rare_residue_error β' ⊞₂ S.dist_le_of_rare_residue_error u), hn] at h1
  linarith

end ExtendedRiemannHypothesis_1.EquivariantResidueModel.GaloisExtensionBounds
