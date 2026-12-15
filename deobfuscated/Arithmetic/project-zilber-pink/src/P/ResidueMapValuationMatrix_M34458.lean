module
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.ExistsUniformTraceBound_M17797
public import P.MapToResidueFieldSmul_M56492
public import P.WeightedMatrixConditionResidue_M53533
public import P.DisjointFiltrationList_M94274

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L) (p : PadicComplexValuation L)

theorem weighted_matrix_condition_residue_1 {u u' y : h.W.M.F} (hu : satisfies_masked_bounds h u) (hu' : satisfies_masked_bounds h u')
    (h_loc_8599 : Mri_100.compatible_ring_filtrations u u') (h0 : u ⊞₂ u' = 0) (hk : Mri_100.weighted_witt_matrix_condition u u' y)
    (hr : Mri_100.compatible_ring_filtrations (h.map_105 p u) (h.map_105 p u')) :
    Mri_100.weighted_witt_matrix_condition (h.map_105 p u) (h.map_105 p u') (h.map_105 p y) ∧ matrix_family_bilinear_form (h.map_105 p y) (h.map_105 p u) = matrix_family_bilinear_form y u ∧
      h.map_105 p (y ⊞₂ u) = h.map_105 p y ⊞₂ h.map_105 p u :=
  NumberFieldVolumes_1.weighted_matrix_condition_residue_1 h p hu hu' h_loc_8599 h0 hk hr

theorem filtered_generator_character_sum {ι : Type} (s : Finset ι) (g : residue_coordinate_space) (I : ι → Finset prime_measure_index)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (c : ι → ℝ≥0) :
    Mri_100.compatible_ring_filtrations (h.map_105 p (prime_power_fiber_scaling_finset_sum s fun i => c i • (FilteredNilpotentGenerators.mk g (I i)).top h.W))
      (h.map_105 p (prime_power_fiber_scaling_finset_sum s fun i => c i • (FilteredNilpotentGenerators.mk g (I i)).exi_106 h.W)) :=
  NumberFieldVolumes_1.filtered_generator_character_sum h p s g I hI c

theorem residue_map_valuation_matrix {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) : h.map_105 p (witt_lift_matrix_condition h.W Z) = witt_lift_matrix_condition (h.A.res p.1.P) Z := by
  unfold witt_lift_matrix_condition
  exact MaskedCoefficientBounds.map_to_residue_field_apply_of_eventual_model h p _ (eventual_residue_model_of_local int_109)

theorem map_top_to_residue_field (B : FilteredNilpotentGenerators) : h.map_105 p (B.top h.W) = B.top (h.A.res p.1.P) := by
  rw [FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement (W := h.W), FilteredNilpotentGenerators.residue_reindex_of_coordinate_agreement (W := h.A.res p.1.P), NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.smul_eq_left_mul_matrix,
    MaskedCoefficientBounds.residue_map_permute, residue_map_valuation_matrix h p (FiniteMeasureModels.loc_finite_coordinate_projection _)]

theorem restriction_commutes (B : FilteredNilpotentGenerators) : h.map_105 p (B.exi_106 h.W) = B.exi_106 (h.A.res p.1.P) := by
  unfold FilteredNilpotentGenerators.exi_106 finite_coordinate_element
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.smul_eq_left_mul_matrix, MaskedCoefficientBounds.residue_map_permute, MaskedCoefficientBounds.map_to_residue_field_apply_of_eventual_model h p _ (eventual_residue_model_top _)]

theorem compatible_pair_smul_generators (B : FilteredNilpotentGenerators) (c : ℝ≥0) :
    Mri_100.compatible_ring_filtrations (h.map_105 p (c • B.top h.W)) (h.map_105 p (c • B.exi_106 h.W)) := by
  rw [MaskedCoefficientBounds.map_105, MaskedCoefficientBounds.map_105, GradedCoefficientSystem.map_to_residue_field_smul_2, GradedCoefficientSystem.map_to_residue_field_smul_2, ← MaskedCoefficientBounds.map_105, ← MaskedCoefficientBounds.map_105, map_top_to_residue_field, restriction_commutes]
  exact (FilteredNilpotentGenerators.adj_100 (W := h.A.res p.1.P) B).smul c

end com_125.Field.Quantitative_1.subspace_bound_condition
