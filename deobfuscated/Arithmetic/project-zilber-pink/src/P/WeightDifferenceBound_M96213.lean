module
public import P.ExistsUniformWeightPowerBound_M38826
public import P.ProfileComparisonNonneg_M16642

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis

variable (w : FlatUltrafilterModel)

theorem weight_difference_bound_1 {sc : RationalUltrascale} {q exponents : ℕ} [NeZero q] [NeZero exponents] {b a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q b)
    (MatrixParameterBounds : w.InvariantPairApproximation sc exponents a) (s : ℝ≥0) {Z X : characteristic_locus → ZMod q} {U₀ : characteristic_locus → ZMod exponents} (hZU : siegel_uniformization_1 (exi_114 Z U₀))
    (hX : siegel_uniformization_1 X) {τ₀ : ℝ} (h_loc_6163 : τ₀ ≤ 1 / 4) (h_arg_2493 : thi_100 (fun ω => exists_uniform_adjoint_residual_bound X ω ≠ exists_uniform_adjoint_residual_bound Z ω + exists_uniform_adjoint_residual_bound U₀ ω) ≤ τ₀) :
    s * profile_comparison sc.n b a - 10000 * s * √sc.T * (sc.e + exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      matrix_family_bilinear_form (J.Y X) (s • MatrixParameterBounds.Y U₀ ⊞₂ s • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) := by
  rw [← ContinuousWeights.smul_metric_cone_box, ContinuousWeights.matrix_family_bilinear_form_smul_right]
  have key := w.joint_uniform_integral_estimate J MatrixParameterBounds hZU hX h_loc_6163 h_arg_2493
  have hφ : 0 ≤ exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hpos : 0 ≤ (s : ℝ) * √sc.T * (sc.e + exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T) :=
    mul_nonneg (mul_nonneg s.2 (Real.sqrt_nonneg _)) (add_nonneg sc.ramification_index_pos.le hφ)
  calc (s : ℝ) * profile_comparison sc.n b a - 10000 * s * √sc.T * (sc.e + exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T)
      ≤ s * (profile_comparison sc.n b a - 1000 * √sc.T * (sc.e + exists_uniform_approximation_exponent (2 * τ₀ + 2 * sc.τ) sc.T)) := by nlinarith
    _ ≤ s * matrix_family_bilinear_form (J.Y X) (MatrixParameterBounds.Y U₀ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) := mul_le_mul_of_nonneg_left key s.2

end com_125
