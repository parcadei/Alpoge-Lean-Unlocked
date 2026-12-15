module
public import P.RelativeDifferentialPointData_M26888
public import P.LogKernelNormEqAdd_M29030

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open scoped NNReal NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition.PairedArithmeticData.GaloisMeasure_5

open Ari_102 MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def padic_valuation_scale (p : PadicComplexValuation L) : ℝ≥0 := (((p.1.P : ℕ) ^ (polynomial_size_2 p - 1) : ℕ) : ℝ≥0)

theorem coe_padic_valuation_scale (p : PadicComplexValuation L) : (padic_valuation_scale p : ℝ) = padic_place_weight p := by
  simp [padic_valuation_scale, padic_place_weight, place_index]

theorem one_le_place_scale (p : PadicComplexValuation L) : 1 ≤ padic_place_weight p := (PlaceDistribution.log_kernel_norm_eq_add p).1

theorem compatible_pair_smul_1 {L' : Type} [CompleteValuedLattice L'] {x x' : Mri_100 L'} (h : Mri_100.compatible_ring_filtrations x x') (t : ℝ≥0) :
    Mri_100.compatible_ring_filtrations (t • x) (t • x') := by
  unfold Mri_100.compatible_ring_filtrations at *
  rw [← smul_metric_cone_box, h, MetricCone.smul_zero_1]

theorem weighted_matrix_condition_smul_2 {L' : Type} [CompleteValuedLattice L'] {x x' z : Mri_100 L'} (h : Mri_100.weighted_witt_matrix_condition x x' z) (t : ℝ≥0) :
    Mri_100.weighted_witt_matrix_condition (t • x) (t • x') z := by
  intro a
  have h' := h a
  unfold Mri_100.filtration_pair_compatible_1 at *
  rw [matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, ← mul_add, h', mul_zero]

theorem le_sqrt_mul_rpow_of_sq_le {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (h : a ^ 2 ≤ B ^ 2) : a ≤ B := by
  nlinarith

end com_125.Field.Quantitative_1.subspace_bound_condition.PairedArithmeticData.GaloisMeasure_5
