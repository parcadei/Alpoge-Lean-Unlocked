module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.MatrixImageMeasureBound_M58216
public import P.GeneratedSublatticeOfWeightParity_M06548
public import P.ModelStatisticStepLower_M48242
public import P.ProdScaledConjugatesEqMinpoly_M42902
public import P.ExistsUniformHeightLowerBound_M64625

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis

namespace MaskedCoefficientBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

end MaskedCoefficientBounds

namespace MaskedCoefficientBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem eventually_model_log_bound : ∃ c : ℝ, ∀ extension_set_of_finset ≥ c, h.measure_extension_condition_1 extension_set_of_finset := by
  classical
  obtain ⟨c1, hc1, exists_square_parameter_configuration⟩ := GaloisConjugates_1.model_statistic_step_error h
  obtain ⟨c2, nor_101, htop⟩ := GaloisNormBounds.exists_uniform_height_lower_bound h
  refine ⟨c2 + 8 * c1, fun extension_set_of_finset extension_size_le => ?_⟩
  intro k E R Q hk hR1 hQ hR hH hg
  set d : ℝ := (Fintype.card h.D : ℝ) with hd
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by
    have : 0 < Fintype.card h.D := by rw [← Module.finrank_eq_card_basis h.b]; exact Module.finrank_pos
    rw [hd]; exact_mod_cast this
  have h_loc_4634 : E.arithmetic_compatibility_of_three_comparisons = k * R := by
    simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hL : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
  set m : ℝ := c1 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * Real.log (4 * d * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) with hm
  have hD := GaloisDescent_1.model_statistic_step_lower h E hQ hg
  have hsum : ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), -h.finite_model_statistic ((E.exi_113 ((Q : L), 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j)) ≤
      ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (-(h.finite_model_statistic (E.map_111 (j + 1)) - h.finite_model_statistic (E.map_111 j)) +
        Real.log Q * (E.toData_1.model_at_level (j + 1)).coefficient_bound_of_algebraic_independence + m) :=
    Finset.sum_le_sum fun j hj => by
      have := exists_square_parameter_configuration E hQ hg (Finset.mem_range.1 hj)
      rw [hm]; linarith
  have h_mem_1115 : ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (h.finite_model_statistic (E.map_111 (j + 1)) - h.finite_model_statistic (E.map_111 j)) =
      h.finite_model_statistic (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) - h.finite_model_statistic (E.map_111 0) := Finset.sum_range_sub (fun j => h.finite_model_statistic (E.map_111 j)) _
  have hrhs : ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (-(h.finite_model_statistic (E.map_111 (j + 1)) - h.finite_model_statistic (E.map_111 j)) +
        Real.log Q * (E.toData_1.model_at_level (j + 1)).coefficient_bound_of_algebraic_independence + m) =
      -(h.finite_model_statistic (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) - h.finite_model_statistic (E.map_111 0)) +
        Real.log Q * ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (E.toData_1.model_at_level (j + 1)).coefficient_bound_of_algebraic_independence +
        ((2 * E.arithmetic_compatibility_of_three_comparisons : ℕ) : ℝ) * m := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, h_mem_1115, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrhs, ← hD, ArithmeticMeasure_12.model_statistic_zero h E] at hsum
  have hΓ := htop E
  have con_105 := ArithmeticMeasure_12.sum_integrals_le_coefficient_bound h E
  have hoff := ArithmeticMeasure_12.uniform_polynomial_criterion_nat h E hg hQ
  have h_le_3798 := ArithmeticMeasure_12.coefficient_bound_le_of_transcendental h E (p := ((Q : L), 1)) hoff.1
  rw [E.toData_1.fiber_value_eq_of_criterion hoff] at h_le_3798
  have ind_103 : ∀ v, (-(E.g v 0 1), E.g v 0 0) = (-((v : ℕ) : L), (1 : L)) := fun v => by
    simp [ArithmeticMeasure_12.prod_scaled_conjugates_eq_minpoly h E hg]
  simp only [ind_103] at h_le_3798
  have h_loc_16965 := mul_le_mul_of_nonneg_left (con_105.trans h_le_3798) hL
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_loc_20691 : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have h_loc_10317 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := by exact_mod_cast h_loc_4634
  have h_loc_2273 : (E.H : ℝ) = k := by exact_mod_cast hH
  obtain ⟨h_loc_2831, h_ne_zero_861, hB0, prime_measure_eq_4, h_le_389, h_loc_23798⟩ := ArithmeticMeasure_12.quadratic_cubic_parameter_bounds exists_normalized_moment_derivative val_151 h_loc_20691
  set Λ : ℝ := Real.log (4 * d * (k : ℝ) ^ 2 * R) with hΛ
  have h_le_3902 : 0 ≤ Λ := Real.log_nonneg h_loc_2831
  have h_le_7367 : Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) ≤ Λ := by
    rw [h_loc_2273, h_loc_10317]; exact Real.log_le_log (by positivity) h_ne_zero_861
  have h_le_7457 : Real.log (4 * d * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) ≤ 2 * Λ := by
    rw [h_loc_10317, hΛ, ← Real.log_rpow (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hB0
  have hcast : ((2 * E.arithmetic_compatibility_of_three_comparisons : ℕ) : ℝ) = 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) := by push_cast; ring
  rw [hcast] at hsum
  have hsq : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by rw [h_loc_10317]; ring
  have h_loc_24386 : 0 ≤ (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by positivity
  have hX : (k : ℝ) ^ 2 * (R : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 * (R : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right prime_measure_eq_4 (by positivity)
  have hA : c2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) ≤ c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by
    rw [hsq]
    calc c2 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1))
        ≤ c2 * ((k : ℝ) ^ 2 * (R : ℝ) ^ 2) * Λ := mul_le_mul_of_nonneg_left h_le_7367 (mul_nonneg nor_101 h_loc_24386)
      _ ≤ c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX nor_101) h_le_3902
  have hle_124 : 0 ≤ Real.log (4 * d * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
    nlinarith)
  have hB1 := ArithmeticMeasure_12.rational_parameter_estimate hc1 (by positivity) h_loc_10317 (by rw [h_loc_10317]; exact h_le_389) hle_124 h_le_7457
  have h_loc_21762 : ((k : ℝ) * R) ^ 2 = (k : ℝ) ^ 2 * (R : ℝ) ^ 2 := by ring
  rw [h_loc_21762] at hB1
  have hB : 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * m ≤ 8 * c1 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by
    rw [hm]
    refine hB1.trans ?_
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by linarith : (0 : ℝ) ≤ 8 * c1)) h_le_3902
    linarith [this]
  have hC : (c2 + 8 * c1) * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ ≤ extension_set_of_finset * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right extension_size_le (by positivity)) h_le_3902
  have hC' : extension_set_of_finset * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ = extension_set_of_finset * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Λ := by ring
  have hAB : c2 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ + 8 * c1 * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ =
      (c2 + 8 * c1) * ((k : ℝ) ^ 3 * (R : ℝ) ^ 2) * Λ := by ring
  show h.height_1 (E.exi_113 ((Q : L), 1)) ≤ ∑ v, h.height_1 (E.z v) +
      Real.log Q * (∑ v, matrix_family_bilinear_form (E.z v) (E.exi_107.exi_113 (-((v : ℕ) : L), 1)) - isi_100 (E.exi_113 ((Q : L), 1)) ^ 2) +
      extension_set_of_finset * (k : ℝ) ^ 3 * (R : ℝ) ^ 2 * Λ
  linarith

end MaskedCoefficientBounds

end com_125.Field
