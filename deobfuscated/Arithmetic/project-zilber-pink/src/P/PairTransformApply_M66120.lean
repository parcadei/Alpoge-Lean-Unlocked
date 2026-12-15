module
public import P.PairedIntegralsEqDiagonal_M43883
public import P.EventuallyNormSubFderivLeSecondVariabl_M49789
public import P.FinitePolynomialSystemEstimate_M25480

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeMeasure_14
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 PrimeMeasureEstimates_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] (D : CommonMeasureFamily W)

theorem pair_transform_apply {e f : characteristic_locus → ZMod p} (he : siegel_uniformization_1 (exi_114 e f)) :
    ∃ B : NormalizedActionData p W.M, B.m = D.m ∧ ∀ γ (d : finite_coordinate_space p), measurable_bounded_on_fundamental_interval p γ → d ≠ 0 → lattice_atlas_compatible p 2 d →
      B.F γ d = D.indicator_transform_at_six γ fun ω => ∑ α : Fin 2, d α * (![e, f] : Fin 2 → characteristic_locus → ZMod p) α ω := by
  have hE : siegel_uniformization_1 fun ω α => (![e, f] : Fin 2 → characteristic_locus → ZMod p) α ω := uniformization_pair_of_ne.2 he
  obtain ⟨matrix_reindex_condition, h_le_3745⟩ := siegel_uniformization_1.exists_filtered_generators hE
  obtain ⟨B, hm, hF, -⟩ := D.lattice_atlas_interval_bound hE h_le_3745
  exact ⟨B, hm, hF⟩

end com_125.Cone.PrimeMeasure_14
