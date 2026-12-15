module
public import P.PolynomialSumBound_M52273
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.IsTranscendenceBasisSumElim_M90161
public import P.DisjointAverageNormDistBounds_M28661
public import P.ExistsUniformTraceBound_M27058
public import P.CompactChartDensityGluing_M69642

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.ScaleStepHypotheses
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

open Classical in
theorem value_direct_sum_ge_log_card {extension_set_of_finset : ℝ} {m0 : ℕ} (hL : EquivariantRadialContraction h extension_set_of_finset m0) (ν : h.LocalDivisorSpaces) {P₁ P₂ : Finset (PadicComplexValuation L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) {Adj_101 y₁ f₁ : h.W.M.F} {δ R₁ m : ℝ} (hδ : 0 < δ)
    (h_le_8008 : δ ≤ R₁) (complexity_functional_splitting : h.type_a_weight_parity_condition Adj_101) (exists_map_of_commuting_action : h.type_a_weight_parity_condition y₁) (admissible_weight_valuation_bound_1 : h.type_a_weight_parity_condition f₁) (sum_range_mul_projector : h.type_a_weight_parity_condition (Adj_101 ⊞₂ y₁))
    (power_series_ideal_1 : scale_radius_condition_1 Adj_101 δ R₁) (my : scale_radius_condition_1 y₁ δ R₁) (matrix_coordinate_polynomial_of_nondegenerate : scale_radius_condition_1 f₁ δ R₁) (mp : scale_radius_condition_1 (Adj_101 ⊞₂ y₁) δ R₁)
    (hE : h.height_1 Adj_101 - m ≤ h.height_1 ((Adj_101 ⊞₂ y₁) ⊞₂ f₁)) :
    0 ≤ m + 2 * (extension_set_of_finset * R₁ * Real.log (2 * R₁ / δ)) - polynomial_sum_bound ν Adj_101 + h.local_divisor_weight ν y₁ +
      ∑ p ∈ P₁, h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b (Adj_101 ⊞₂ y₁) (ν.n p) +
      (h.height_1 f₁ - ∑ p ∈ P₂, h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b f₁ (ν.n p)) +
      ∑ p ∈ P₂, h.log_place_weight p * (h.exists_alg_closed_valuation_extension p).b ((Adj_101 ⊞₂ y₁) ⊞₂ f₁) (ν.n p) := by
  classical
  have h1 := hL.box Adj_101 y₁ δ R₁ hδ h_le_8008 complexity_functional_splitting exists_map_of_commuting_action power_series_ideal_1 my ν ∅ (by simp)
  have h2 := hL.box (Adj_101 ⊞₂ y₁) f₁ δ R₁ hδ h_le_8008 sum_range_mul_projector admissible_weight_valuation_bound_1 mp matrix_coordinate_polynomial_of_nondegenerate
    (⟨P₂, ν.n, ν.compact_chart_density_gluing⟩ : h.LocalDivisorSpaces) ∅ (by simp)
  simp only [Finset.sum_empty, add_zero] at h1 h2
  simp only [MaskedCoefficientBounds.local_divisor_weight, polynomial_sum_bound, hsupp, Finset.sum_union hdisj] at h1 h2 ⊢
  linarith

end com_125.Field.Quantitative_1.ScaleStepHypotheses
