module
public import P.SubmoduleValueEqLimit_M62837
public import P.GeneratedSubspacesHeightComparison_M93467
public import P.ArithmeticCompatibilityOfThreeComparis_M54693
public import P.ExistsMarkedCurveFamily_M13905

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis
namespace NumberFieldVolumes_2
open ArithmeticMeasures
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ}

theorem generated_sublattice_sum_1 {κ κ' : Type} [Fintype κ] [Fintype κ'] {S : h.W.M.Sub κ} {S' : h.W.M.Sub κ'}
    (hS : h.W.GeneratedSublattice S) (hS' : h.W.GeneratedSublattice S') : h.W.GeneratedSublattice (S.sum_index_submodule S') := by
  exact int_102.GeneratedSublattice.sum_index_submodule hS hS'

theorem saturated_weighted_sublattice {κ : Type} [Fintype κ] {U : κ → h.W.M.Sub Unit} (hU : ∀ j, h.W.GeneratedSublattice (U j)) :
    h.W.GeneratedSublattice (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) := by
  exact weighted_atlas_transform.PolynomialMatrixFamilies.generated_sublattice_product hU

theorem generated_sublattice_pow {κ : Type} [Fintype κ] {U : h.W.M.Sub Unit} (hU : h.W.GeneratedSublattice U) :
    h.W.GeneratedSublattice (int_102.Sub.pow κ U) := by
  rw [← weighted_atlas_transform.MatrixPolynomials.weighted_tensor_sum_integral]
  exact weighted_atlas_transform.PolynomialMatrixFamilies.generated_sublattice_product fun _ => hU

end NumberFieldVolumes_2
end com_125.Field
