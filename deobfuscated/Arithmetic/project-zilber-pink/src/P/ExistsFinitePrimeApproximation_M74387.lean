module
public import P.PolynomialSumBound_M52273
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.IsTranscendenceBasisSumElim_M90161
public import P.ExistsSupportedHeightApproximation_M68618
public import P.LocalDivisorWeightNonneg_M14591
public import P.MatrixBoundsOfEntrywiseApprox_M14974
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

theorem exists_finite_prime_approximation {extension_set_of_finset : ℝ} {m0 : ℕ} (hL : EquivariantRadialContraction h extension_set_of_finset m0) {y : h.W.M.F} {R B δ : ℝ} {I I₀ : Finset prime_measure_index}
    (hy : h.IsRat y R B) (hI : supported_on_variables I y) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 1 ≤ R) :
    ∃ (y' : h.W.M.F) (J : Finset prime_measure_index), Disjoint J I₀ ∧ h.type_a_weight_parity_condition y' ∧ scale_radius_condition_1 y' δ (extension_set_of_finset * R + 2) ∧
      supported_on_variables (I ∪ J) y' ∧ isi_100 (exi_148 y') ≤ 3 * δ ∧ dist y' y ≤ extension_set_of_finset * isi_100 (exi_148 y) + 3 * δ ∧
      h.height_1 y' ≤ B + extension_set_of_finset * R * Real.log (2 * R / δ) ∧
      ∀ ν : h.LocalDivisorSpaces, h.local_divisor_weight ν y' ≤ h.local_divisor_weight ν y + extension_set_of_finset * R * Real.log (2 * R / δ) +
        (extension_set_of_finset * isi_100 (exi_148 y) + 3 * δ) * h.local_divisor_measure ν := by
  obtain ⟨y₁, J, blo_104, hI₁, hr₁, hd₁, hp₁, h_le_6526⟩ := hL.extension_set_bound y R B δ I I₀ hy hI hR hδ hδ1
  obtain ⟨w, h_loc_15996, h_mem_1975, hwI, h_loc_7383, h_loc_18223⟩ :=
    GaloisSubobject.exists_supported_height_approximation h.toExt (R' := extension_set_of_finset * R + 2) hδ hr₁.fin hr₁.range (by linarith) hI₁
  refine ⟨w, J, blo_104, h_loc_15996, h_mem_1975, hwI, ?_, ?_, ?_, ?_⟩
  · have := ModularMeasures.projector_value_le_add_dist w y₁
    linarith
  · have := dist_triangle w y₁ y
    linarith
  · have := hr₁.ht
    exact h_loc_7383.trans this
  · intro ν
    have polynomial_criterion_of_level_bounds := local_divisor_weight_nonneg h ν
    have hb := polynomial_sum_lipschitz h ν w y₁
    have h_le_1648 : h.local_divisor_weight ν w = h.height_1 w - polynomial_sum_bound ν w := rfl
    have hlo_117 : h.local_divisor_weight ν y₁ = h.height_1 y₁ - polynomial_sum_bound ν y₁ := rfl
    have hb' := (abs_le.mp hb).1
    have h1 : dist w y₁ * h.local_divisor_measure ν ≤ 2 * δ * h.local_divisor_measure ν :=
      mul_le_mul_of_nonneg_right h_loc_18223 polynomial_criterion_of_level_bounds
    have h2 : dist y₁ y * h.local_divisor_measure ν ≤ (extension_set_of_finset * isi_100 (exi_148 y) + δ) * h.local_divisor_measure ν :=
      mul_le_mul_of_nonneg_right hd₁ polynomial_criterion_of_level_bounds
    have h3 := h_le_6526 ν
    rw [h_le_1648]
    nlinarith

end com_125.Field.Quantitative_1.ScaleStepHypotheses
