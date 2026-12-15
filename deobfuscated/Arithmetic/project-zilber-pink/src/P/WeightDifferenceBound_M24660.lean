module
public import P.ExistsUniformWeightPowerBound_M89921
public import P.JointUniformIntegralEstimate_M38157
public import P.BinarySumComm_M19347
public import P.MatrixFamilyPairingComm_M50574

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem weight_difference_bound_1 {sc : RationalUltrascale} {β : L ≃ₐ[ℚ] L} {q exponents : ℕ} [NeZero q] [NeZero exponents] {b a : ℕ → ℝ → ℝ≥0}
    (J : w.InvariantPairApproximation sc β q b) (hc : w.extension_set_of_finset ≤ sc.T) (MatrixParameterBounds : w.InvariantPairApproximation sc β exponents a) (s : ℝ≥0) {Z X : characteristic_locus → mem_of_coordinate_extension w.D q}
    {U₀ : characteristic_locus → mem_of_coordinate_extension w.D exponents} (hZU : siegel_uniformization_1 (exi_114 Z U₀)) (hX : siegel_uniformization_1 X) {τ₀ : ℝ} (h_loc_6163 : τ₀ ≤ 1 / 4)
    (h_arg_2493 : thi_100 (fun o => w.conjugate_integer_family β X o ≠ w.conjugate_integer_family β Z o + w.conjugate_integer_family β U₀ o) ≤ τ₀) :
    s * profile_comparison sc.n b a - 10000 * s * √sc.T * (sc.e + exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      matrix_family_bilinear_form (J.Y X) (s • MatrixParameterBounds.Y U₀ ⊞₂ s • witt_lift_matrix_condition w.W Z) := by
  rw [← ContinuousWeights.smul_metric_cone_box, ContinuousWeights.matrix_family_bilinear_form_smul_right]
  have key := w.joint_uniform_integral_estimate J hc MatrixParameterBounds hZU hX h_loc_6163 h_arg_2493
  have hφ : 0 ≤ exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hpos : 0 ≤ (s : ℝ) * √sc.T * (sc.e + exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) :=
    mul_nonneg (mul_nonneg s.2 (Real.sqrt_nonneg _)) (add_nonneg sc.ramification_index_pos.le hφ)
  calc (s : ℝ) * profile_comparison sc.n b a - 10000 * s * √sc.T * (sc.e + exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T)
      ≤ s * (profile_comparison sc.n b a - 1000 * √sc.T * (sc.e + exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T)) := by nlinarith
    _ ≤ s * matrix_family_bilinear_form (J.Y X) (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.W Z) := mul_le_mul_of_nonneg_left key s.2

end com_125.Field.Quantitative_1
