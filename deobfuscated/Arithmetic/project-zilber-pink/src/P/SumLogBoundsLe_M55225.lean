module
public import P.DerivationExpansionComparison_M85044
public import P.DegreeFiltrationFormula_M90104
public import P.SublatticeWeightTop_M83406
public import P.FiniteModelStatisticLeSumHeight_M11731
public import P.ReprEqTraceMul_M01379

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field.AdelicMeasure_6.GaloisMeasure_2
open Ari_102 MetricCone Had_100

namespace LocalDistribution

theorem log_two_le_log_product (H arithmetic_compatibility_of_three_comparisons : ℕ) (hH : 1 ≤ H) :
    Real.log 2 ≤ Real.log (2 * H * ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) := by
  have hle_101 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h_loc_21076 : (0 : ℝ) ≤ arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  exact Real.log_le_log (by norm_num) (by nlinarith)

theorem le_log_scaled_product (H arithmetic_compatibility_of_three_comparisons : ℕ) (hH : 1 ≤ H) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ x / Real.log 2 * Real.log (2 * H * ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) := by
  have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 := log_two_le_log_product H arithmetic_compatibility_of_three_comparisons hH
  calc x = x / Real.log 2 * Real.log 2 := by rw [div_mul_cancel₀ _ exc_100.ne']
    _ ≤ x / Real.log 2 * Real.log (2 * H * ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hx exc_100.le)

theorem logarithmic_valuation_height_bound (H arithmetic_compatibility_of_three_comparisons e : ℕ) (hH : 1 ≤ H) (he : e - 1 ≤ 2 * arithmetic_compatibility_of_three_comparisons) {extension_set_of_finset : ℝ} (extension_size_le : 1 ≤ extension_set_of_finset) :
    ((2 * arithmetic_compatibility_of_three_comparisons : ℕ) : ℝ) * Real.log (extension_set_of_finset * (2 * (H : ℝ)) ^ (e - 1)) ≤
      2 * (Real.log extension_set_of_finset / Real.log 2) * (((arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * Real.log (2 * H * ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1))) +
        4 * (((arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * Real.log (2 * H * ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1))) := by
  have hle_101 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h_loc_21076 : (0 : ℝ) ≤ arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  set ℓ := Real.log (2 * H * ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) with hℓ
  have h_ne_zero_134 : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) (log_two_le_log_product H arithmetic_compatibility_of_three_comparisons hH)
  have h_ne_zero_311 : 0 ≤ Real.log extension_set_of_finset := Real.log_nonneg extension_size_le
  have h_loc_10530 := le_log_scaled_product H arithmetic_compatibility_of_three_comparisons hH h_ne_zero_311
  rw [← hℓ] at h_loc_10530
  have h_le_5243 : Real.log (extension_set_of_finset * (2 * (H : ℝ)) ^ (e - 1)) =
      Real.log extension_set_of_finset + ((e - 1 : ℕ) : ℝ) * Real.log (2 * (H : ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have he1 : ((e - 1 : ℕ) : ℝ) ≤ 2 * arithmetic_compatibility_of_three_comparisons := by exact_mod_cast he
  have h_le_6106 : 0 ≤ Real.log (2 * (H : ℝ)) := Real.log_nonneg (by linarith)
  have h_le_5084 : Real.log (2 * (H : ℝ)) ≤ ℓ := Real.log_le_log (by linarith) (by nlinarith)
  have definable_formula_exists_arrays : ((e - 1 : ℕ) : ℝ) * Real.log (2 * (H : ℝ)) ≤ (2 * arithmetic_compatibility_of_three_comparisons) * ℓ :=
    mul_le_mul he1 h_le_5084 h_le_6106 (by positivity)
  have eva_104 := mul_le_mul_of_nonneg_left definable_formula_exists_arrays (by positivity : (0 : ℝ) ≤ 2 * arithmetic_compatibility_of_three_comparisons)
  have bracket_quadratic_form_le := mul_le_mul_of_nonneg_left h_loc_10530 (by positivity : (0 : ℝ) ≤ 2 * arithmetic_compatibility_of_three_comparisons)
  have h_ne_zero_861 : 0 ≤ Real.log extension_set_of_finset / Real.log 2 := div_nonneg h_ne_zero_311 (Real.log_pos (by norm_num)).le
  have definable_exists_finite_coefficient_data : (arithmetic_compatibility_of_three_comparisons : ℝ) * (Real.log extension_set_of_finset / Real.log 2 * ℓ) ≤ ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * (Real.log extension_set_of_finset / Real.log 2 * ℓ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have normal_level_polynomial_bound : (arithmetic_compatibility_of_three_comparisons : ℝ) * arithmetic_compatibility_of_three_comparisons * ℓ ≤ ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * ℓ :=
    mul_le_mul_of_nonneg_right (by nlinarith) h_ne_zero_134
  rw [h_le_5243]; push_cast
  linarith only [bracket_quadratic_form_le, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound]

theorem sum_log_bounds_le (H arithmetic_compatibility_of_three_comparisons e : ℕ) (hH : 1 ≤ H) (he1 : 1 ≤ e) (intertwine_transformed_operator : e ≤ 2 * arithmetic_compatibility_of_three_comparisons) :
    3 * scaled_observable_preserves_invariant_tensors (e + 2 * (2 * arithmetic_compatibility_of_three_comparisons)) ≤ 72 * (((arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * Real.log (2 * H * ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1))) := by
  have hle_101 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have h_loc_21076 : (0 : ℝ) ≤ arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  have h_loc_7222 := log_two_le_log_product H arithmetic_compatibility_of_three_comparisons hH
  set ℓ := Real.log (2 * H * ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) with hℓ
  have h_ne_zero_134 : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) h_loc_7222
  have hm1 : (1 : ℝ) ≤ (e : ℝ) + 2 * (2 * arithmetic_compatibility_of_three_comparisons) := by
    have : (1 : ℝ) ≤ e := by exact_mod_cast he1
    linarith
  have h_loc_20933 : (e : ℝ) + 2 * (2 * arithmetic_compatibility_of_three_comparisons) ≤ 6 * ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1) := by
    have : (e : ℝ) ≤ 2 * arithmetic_compatibility_of_three_comparisons := by exact_mod_cast intertwine_transformed_operator
    linarith
  have h_loc_9582 : Real.log (8 * (2 * H * ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1))) = 3 * Real.log 2 + ℓ := by
    rw [Real.log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  have hle : Real.log (2 * ((e : ℝ) + 2 * (2 * arithmetic_compatibility_of_three_comparisons))) ≤ Real.log (8 * (2 * H * ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1))) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have exh_100 : Real.log (2 * ((e : ℝ) + 2 * (2 * arithmetic_compatibility_of_three_comparisons))) ≤ 4 * ℓ := by linarith
  have hle_124 : 0 ≤ Real.log (2 * ((e : ℝ) + 2 * (2 * arithmetic_compatibility_of_three_comparisons))) := Real.log_nonneg (by linarith)
  have hmul : ((e : ℝ) + 2 * (2 * arithmetic_compatibility_of_three_comparisons)) * Real.log (2 * ((e : ℝ) + 2 * (2 * arithmetic_compatibility_of_three_comparisons))) ≤
      (6 * ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) * (4 * ℓ) := mul_le_mul h_loc_20933 exh_100 hle_124 (by linarith)
  have hnl : ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * ℓ ≤ ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * ℓ :=
    mul_le_mul_of_nonneg_right (by nlinarith) h_ne_zero_134
  simp only [scaled_observable_preserves_invariant_tensors]; push_cast
  linarith only [hmul, hnl]

theorem quadratic_log_height_bound (H arithmetic_compatibility_of_three_comparisons e : ℕ) (hH : 1 ≤ H) (intertwine_transformed_operator : e ≤ 2 * arithmetic_compatibility_of_three_comparisons) {x : ℝ} (hx : 0 ≤ x) :
    3 * ((e : ℝ) + 2 * (2 * arithmetic_compatibility_of_three_comparisons)) * x ≤
      18 * (x / Real.log 2) * (((arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * Real.log (2 * H * ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1))) := by
  have h_loc_21076 : (0 : ℝ) ≤ arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  have hxB := le_log_scaled_product H arithmetic_compatibility_of_three_comparisons hH hx
  set ℓ := Real.log (2 * H * ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) with hℓ
  have h_ne_zero_134 : 0 ≤ ℓ := le_trans (Real.log_nonneg (by norm_num)) (log_two_le_log_product H arithmetic_compatibility_of_three_comparisons hH)
  have hB0 : 0 ≤ x / Real.log 2 := div_nonneg hx (Real.log_pos (by norm_num)).le
  have h_loc_20933 : (e : ℝ) + 2 * (2 * arithmetic_compatibility_of_three_comparisons) ≤ 6 * ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1) := by
    have : (e : ℝ) ≤ 2 * arithmetic_compatibility_of_three_comparisons := by exact_mod_cast intertwine_transformed_operator
    linarith
  have r1 : ((e : ℝ) + 2 * (2 * arithmetic_compatibility_of_three_comparisons)) * x ≤ (6 * ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) * (x / Real.log 2 * ℓ) :=
    mul_le_mul h_loc_20933 hxB hx (by linarith)
  have r2 : ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * (x / Real.log 2 * ℓ) ≤ ((arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * (x / Real.log 2 * ℓ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  linarith only [r1, r2]

end LocalDistribution

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem neg_model_statistic_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k) (e : ℕ), 1 ≤ e → e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons →
    -h.finite_model_statistic (E.map_111 e) ≤ unimodular_lift_bound h c E := by
  obtain ⟨extension_set_of_finset, extension_size_le, hnorm⟩ := GaloisArithmetic_1.base_change_coordinate_bound h
  have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_le_6620 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have h_ne_zero_311 : 0 ≤ Real.log extension_set_of_finset := Real.log_nonneg extension_size_le
  have h_ne_zero_861 : 0 ≤ Real.log extension_set_of_finset / Real.log 2 := div_nonneg h_ne_zero_311 exc_100.le
  have hB0 : 0 ≤ Real.log (Fintype.card h.D) / Real.log 2 := div_nonneg h_le_6620 exc_100.le
  refine ⟨2 * (Real.log extension_set_of_finset / Real.log 2) + 76 + 18 * (Real.log (Fintype.card h.D) / Real.log 2),
    by positivity, ?_⟩
  intro k E e he1 intertwine_transformed_operator
  obtain ⟨hw, homogeneous_pred⟩ := NumberFieldGalois_10.finite_model_statistic_le_sum_height h E
  have h_loc_17889 : E.map_111 e =
      (PrimeMatrixMethods.lam E.z E.R).exi_108 ((block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R e).map (algebraMap (𝓞 L) L)) :=
    degree_filtration_formula (algebraMap (𝓞 L) L) E.toData_1 E.exists_factorial_unit_threshold_of_std E.cast E.one e
  have hle_101 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have ten_101 : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (e - 1) := one_le_pow₀ (by linarith)
  have hN : (1 : ℝ) ≤ extension_set_of_finset * (2 * (E.H : ℝ)) ^ (e - 1) := one_le_mul_of_one_le_of_one_le extension_size_le ten_101
  have hnt : rational_matrix_height_bound (derivation_frame_base_change h.b (toF (block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R e))) (extension_set_of_finset * (2 * (E.H : ℝ)) ^ (e - 1)) :=
    hnorm _ _ (fun i j => observable_coordinate_house_bound E.exists_factorial_unit_threshold_of_std E.bound E.R e i j)
  have key := Ext.log_card_error_lower_bound h.toExt _ hw (block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R e) hN hnt
  have hG : h.finite_model_statistic ((PrimeMatrixMethods.lam E.z E.R).exi_108 (toF (block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R e))) = h.finite_model_statistic (E.map_111 e) := by
    rw [h_loc_17889]
  have h_le_124 : Fintype.card (PrimeMatrixMethods.ObservableFiltrationHypotheses E.R) = 2 * E.arithmetic_compatibility_of_three_comparisons := PrimeMatrixMethods.card_observable_filtration E.R
  rw [hG, h_le_124, Fintype.card_fin] at key
  have l1 := LocalDistribution.logarithmic_valuation_height_bound E.H E.arithmetic_compatibility_of_three_comparisons e E.one_le (by omega) extension_size_le
  have exists_square_decomposition_of_quartic := LocalDistribution.sum_log_bounds_le E.H E.arithmetic_compatibility_of_three_comparisons e E.one_le he1 intertwine_transformed_operator
  have exi_119 := LocalDistribution.quadratic_log_height_bound E.H E.arithmetic_compatibility_of_three_comparisons e E.one_le intertwine_transformed_operator h_le_6620
  unfold unimodular_lift_bound
  push_cast at key l1
  linarith only [key, homogeneous_pred, l1, exists_square_decomposition_of_quartic, exi_119]

end com_125.Field.AdelicMeasure_6.GaloisMeasure_2
