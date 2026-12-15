module

public import P.DistLeOfRareResidueError_M97387
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.NormalizeEqSelfOfZero_M27767
public import P.PreservedUnderNonnegShift_M98724

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantResidueModel.EquivariantResidueDensity
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L}
  (S : EquivariantResidueModel h c p)

theorem fraction_ring_product_criterion {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : siegel_uniformization_1 (exi_114 Z Z'))
    (t : ℝ≥0) : ∃ u' : h.W.M.F, Quantitative_1.satisfies_masked_bounds h u' ∧ Mri_100.compatible_ring_filtrations (t • witt_lift_matrix_condition h.W Z) u' ∧
      (∀ y : h.W.M.F, bou_100 Z y → Mri_100.weighted_witt_matrix_condition (t • witt_lift_matrix_condition h.W Z) u' y) ∧
      ∀ y : h.W.M.F, mem_polar_cone_1 y → bou_100 Z' y → Mri_100.weighted_witt_matrix_condition (t • witt_lift_matrix_condition h.W Z) u' y := by
  haveI : h.W.IsDense := h.is_dense_of_hypotheses
  obtain ⟨matrix_reindex_condition, hIs, residue_pair_value_1⟩ := siegel_uniformization_1.periodic_relation_of_coefficients int_109.exists_level_three_translate int_109.alg_100
  have htop : matrix_reindex_condition.top h.W = witt_lift_matrix_condition h.W Z := FilteredNilpotentGenerators.Is.top (W := h.W) hIs
  have h_loc_8599 : Mri_100.compatible_ring_filtrations (witt_lift_matrix_condition h.W Z) (matrix_reindex_condition.exi_106 h.W) := by
    rw [← htop]
    exact FilteredNilpotentGenerators.adj_100 (W := h.W) matrix_reindex_condition
  refine ⟨t • matrix_reindex_condition.exi_106 h.W, (com_125.Field.Quantitative_1.filtered_generators_condition matrix_reindex_condition).smul t, h_loc_8599.smul t, ?_, ?_⟩
  · intro y hy
    have hk : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition h.W Z) (matrix_reindex_condition.exi_106 h.W) y := by
      rw [← htop]
      exact FilteredNilpotentGenerators.weighted_condition_of_power_series (W := h.W) (bou_100.on hy (le_of_eq hIs.symm))
    exact h_loc_8599.weighted_matrix_condition_smul_1 hk t
  · intro y _ hy
    have hk : Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition h.W Z) (matrix_reindex_condition.exi_106 h.W) y := by
      rw [← htop]
      exact FilteredNilpotentGenerators.local_affine_relation (W := h.W) (bou_100.exists_common_exceptional_integer (W := h.W) hy residue_pair_value_1)
    exact h_loc_8599.weighted_matrix_condition_smul_1 hk t

end ExtendedRiemannHypothesis_1.EquivariantResidueModel.EquivariantResidueDensity
