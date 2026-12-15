module
public import P.ExistsDerivationOverAlgebraicExtension_M42796
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.FinsetSumCharacterCongr_M50030
public import P.WeightedFiberEstimate_M51880

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem filtered_pair_compatible (B : FilteredNilpotentGenerators) : Mri_100.compatible_ring_filtrations (B.top h.W) (B.exi_106 h.W) :=
  FilteredNilpotentGenerators.adj_100 (W := h.W) B

theorem top_matrix_condition (B : FilteredNilpotentGenerators) {y : h.W.M.F} (hy : B.power_series_evaluation_condition y) : Mri_100.weighted_witt_matrix_condition (B.top h.W) (B.exi_106 h.W) y := by
  haveI := h.toExt.is_dense_of_hypotheses
  exact ((filtered_pair_compatible h B).weighted_condition_iff_elimination).2 (PrimeIndexedMeasures.elimination_of_disjoint (W := h.W) hy)

theorem weighted_and_vanishing_of_polar (B : FilteredNilpotentGenerators) {y : h.W.M.F} (hy : mem_polar_cone_1 y) (hoff : B.uniform_polynomial_criterion h.W y) :
    Mri_100.weighted_witt_matrix_condition (B.top h.W) (B.exi_106 h.W) y ∧ matrix_family_bilinear_form (B.top h.W) y = 0 ∧ matrix_family_bilinear_form (B.exi_106 h.W) y = 0 := by
  haveI := h.toExt.is_dense_of_hypotheses
  exact pair_vanishing_of_compatible (filtered_pair_compatible h B) ⟨(FilteredNilpotentGenerators.preserved_under_nonneg_shift (W := h.W) B).1, (FilteredNilpotentGenerators.power_series_evaluation_conditions (W := h.W) B).1⟩
    ⟨(FilteredNilpotentGenerators.preserved_under_nonneg_shift (W := h.W) B).2, (FilteredNilpotentGenerators.power_series_evaluation_conditions (W := h.W) B).2⟩ hoff

theorem weighted_matrix_condition_add_1 (B : FilteredNilpotentGenerators) {y y' : h.W.M.F} (hy : Mri_100.weighted_witt_matrix_condition (B.top h.W) (B.exi_106 h.W) y)
    (hy' : Mri_100.weighted_witt_matrix_condition (B.top h.W) (B.exi_106 h.W) y') : Mri_100.weighted_witt_matrix_condition (B.top h.W) (B.exi_106 h.W) (y ⊞₂ y') :=
  (filtered_pair_compatible h B).weighted_matrix_condition_add_2 hy hy'

theorem scaled_valuation_matrix_condition (B : FilteredNilpotentGenerators) {c : ℝ≥0} (hc : c ≠ 0) {y : h.W.M.F}
    (hy : Mri_100.weighted_witt_matrix_condition (B.top h.W) (B.exi_106 h.W) y) :
    Mri_100.compatible_ring_filtrations (c • B.top h.W) (c • B.exi_106 h.W) ∧ Mri_100.weighted_witt_matrix_condition (c • B.top h.W) (c • B.exi_106 h.W) y :=
  ⟨(filtered_pair_compatible h B).smul c, (filtered_pair_compatible h B).weighted_matrix_condition_smul_1 hy c⟩

end com_125.Field.Quantitative_1.subspace_bound_condition
