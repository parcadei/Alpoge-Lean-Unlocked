module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.DegreeFiltrationFormula_M90104
public import P.SublatticeWeightTop_M83406
public import P.FiniteModelStatisticLeSumHeight_M11731
public import P.ReprEqTraceMul_M01379

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102
namespace GaloisNormBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem exists_uniform_height_lower_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k),
    -∑ v, h.height_1 (E.z v) - c * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.H * (E.arithmetic_compatibility_of_three_comparisons + 1)) ≤ h.finite_model_statistic (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) := by
  obtain ⟨extension_set_of_finset, extension_size_le, hnorm⟩ := GaloisArithmetic_1.base_change_coordinate_bound h
  set K0 : ℝ := 2 * Real.log extension_set_of_finset + 18 * Real.log 12 + 18 * Real.log (Fintype.card h.D) with hK0
  have h_le_6432 : 0 ≤ Real.log extension_set_of_finset := Real.log_nonneg extension_size_le
  have h_le_6487 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have h_le_874 : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
  have h_le_504 : 0 ≤ K0 := by rw [hK0]; linarith
  have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 ≤ K0 / Real.log 2 := div_nonneg h_le_504 exc_100.le
  refine ⟨K0 / Real.log 2 + 22, by linarith, fun {k} E => ?_⟩
  set X : ℝ := Real.log (2 * E.H * (E.arithmetic_compatibility_of_three_comparisons + 1)) with hX
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hr0 : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  have hpos : 0 < 2 * (E.H : ℝ) * (E.arithmetic_compatibility_of_three_comparisons + 1) := by positivity
  have hX2 : Real.log 2 ≤ X := Real.log_le_log (by norm_num) (by nlinarith)
  have h_loc_24386 : 0 ≤ X := le_trans exc_100.le hX2
  obtain ⟨h_le_3234, h_arg_5308⟩ := NumberFieldGalois_10.finite_model_statistic_le_sum_height h E
  have h_loc_17889 : E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons) = (PrimeMatrixMethods.lam E.z E.R).exi_108 (toF (block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R (2 * E.arithmetic_compatibility_of_three_comparisons))) :=
    degree_filtration_formula (algebraMap (𝓞 L) L) E.toData_1 E.exists_factorial_unit_threshold_of_std (fun v => E.cast v) E.one (2 * E.arithmetic_compatibility_of_three_comparisons)
  have h_loc_2879 : ∀ i j, NumberField.house ((block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R (2 * E.arithmetic_compatibility_of_three_comparisons) i j : 𝓞 L) : L) ≤
      (2 * (E.H : ℝ)) ^ (2 * E.arithmetic_compatibility_of_three_comparisons - 1) :=
    fun i j => observable_coordinate_house_bound E.exists_factorial_unit_threshold_of_std (H := (E.H : ℝ)) (fun v i j => E.bound v i j) E.R (2 * E.arithmetic_compatibility_of_three_comparisons) i j
  have hN1 : (1 : ℝ) ≤ extension_set_of_finset * (2 * (E.H : ℝ)) ^ (2 * E.arithmetic_compatibility_of_three_comparisons - 1) := by
    have : (1 : ℝ) ≤ (2 * (E.H : ℝ)) ^ (2 * E.arithmetic_compatibility_of_three_comparisons - 1) := one_le_pow₀ (by linarith)
    nlinarith
  have hcomap := Ext.log_card_error_lower_bound h.toExt (PrimeMatrixMethods.lam E.z E.R) h_le_3234 (block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R (2 * E.arithmetic_compatibility_of_three_comparisons)) hN1
    (hnorm (block_interpolation_matrix E.exists_factorial_unit_threshold_of_std E.R (2 * E.arithmetic_compatibility_of_three_comparisons)) _ h_loc_2879)
  have hcard : Fintype.card (PrimeMatrixMethods.ObservableFiltrationHypotheses E.R) = 2 * E.arithmetic_compatibility_of_three_comparisons := PrimeMatrixMethods.card_observable_filtration _
  rw [hcard, Fintype.card_fin] at hcomap
  push_cast at hcomap
  rw [h_loc_17889]
  have h_le_5243 : Real.log (extension_set_of_finset * (2 * (E.H : ℝ)) ^ (2 * E.arithmetic_compatibility_of_three_comparisons - 1)) ≤ Real.log extension_set_of_finset + 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * X := by
    have h_loc_530 : 0 < 2 * (E.H : ℝ) := by linarith
    rw [Real.log_mul (by linarith) (pow_ne_zero _ h_loc_530.ne'), Real.log_pow]
    have hl : Real.log (2 * (E.H : ℝ)) ≤ X := Real.log_le_log h_loc_530 (by nlinarith)
    have hlo_200 : 0 ≤ Real.log (2 * (E.H : ℝ)) := Real.log_nonneg (by linarith)
    have hc : ((2 * E.arithmetic_compatibility_of_three_comparisons - 1 : ℕ) : ℝ) ≤ 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) := by
      have : 2 * E.arithmetic_compatibility_of_three_comparisons - 1 ≤ 2 * E.arithmetic_compatibility_of_three_comparisons := Nat.sub_le _ _
      exact_mod_cast this
    have hc0 : (0 : ℝ) ≤ ((2 * E.arithmetic_compatibility_of_three_comparisons - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have exists_homogeneous_specialization : scaled_observable_preserves_invariant_tensors (2 * E.arithmetic_compatibility_of_three_comparisons + 2 * (2 * E.arithmetic_compatibility_of_three_comparisons)) ≤ 6 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * (Real.log 12 + X) := by
    unfold scaled_observable_preserves_invariant_tensors
    have he : ((2 * E.arithmetic_compatibility_of_three_comparisons + 2 * (2 * E.arithmetic_compatibility_of_three_comparisons) : ℕ) : ℝ) = 6 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) := by push_cast; ring
    rw [he]
    rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast h0
      have hle : Real.log (2 * (6 * (E.arithmetic_compatibility_of_three_comparisons : ℝ))) ≤ Real.log 12 + X := by
        rw [hX, ← Real.log_mul (by norm_num) hpos.ne']
        exact Real.log_le_log (by positivity) (by nlinarith)
      exact mul_le_mul_of_nonneg_left      hle (by positivity)
  have constraint_indicator_product : 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * Real.log (extension_set_of_finset * (2 * (E.H : ℝ)) ^ (2 * E.arithmetic_compatibility_of_three_comparisons - 1)) ≤
      2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * (Real.log extension_set_of_finset + 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * X) :=
    mul_le_mul_of_nonneg_left h_le_5243 (by positivity)
  have binary_cubic_value_1 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with h0 | h0
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast h0
      nlinarith
  have dedekind_weierstrass_of_integrality : K0 ≤ K0 / Real.log 2 * X := by
    have := mul_le_mul_of_nonneg_left hX2 hq
    rwa [div_mul_cancel₀ _ exc_100.ne'] at this
  have extend_with_witnesses : (E.arithmetic_compatibility_of_three_comparisons : ℝ) * K0 ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * (K0 / Real.log 2 * X) :=
    le_trans (mul_le_mul_of_nonneg_right binary_cubic_value_1 h_le_504) (mul_le_mul_of_nonneg_left dedekind_weierstrass_of_integrality (by positivity))
  have G2 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) * X ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * X := mul_le_mul_of_nonneg_right binary_cubic_value_1 h_loc_24386
  have assemble_complex_blocks : (E.arithmetic_compatibility_of_three_comparisons : ℝ) * Real.log 12 * 18 + (E.arithmetic_compatibility_of_three_comparisons : ℝ) * Real.log (Fintype.card h.D) * 18 +
      (E.arithmetic_compatibility_of_three_comparisons : ℝ) * Real.log extension_set_of_finset * 2 = (E.arithmetic_compatibility_of_three_comparisons : ℝ) * K0 := by rw [hK0]; ring
  nlinarith [constraint_indicator_product, exists_homogeneous_specialization, extend_with_witnesses, G2, assemble_complex_blocks, h_arg_5308, hcomap]

end GaloisNormBounds
end com_125.Field
