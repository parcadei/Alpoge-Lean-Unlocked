module
public import P.UltrafilterGaloisBounds_M67883

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.FiltrationBreakpoints.FinitePlaceMeasure_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem secondary_scale_error_bound {T T₂ e₁ e₂ G₁ G₂ extension_set_of_finset : ℝ} {c₂ d N : ℕ} (hT : 100 ≤ T) (hT₂ : T₂ = T ^ 30)
    (he₁ : e₁ = (T₂ ^ (c₂ + 10))⁻¹) (he₂ : e₂ = (T₂ ^ c₂)⁻¹) (h_arg_4721 : e₂ ≤ 1 / T₂) (hN : (N : ℝ) ≤ T ^ 5)
    (hd : (d : ℝ) ≤ T) (extension_size_le : extension_set_of_finset ^ 10 ≤ T) (hG₁ : 0 ≤ G₁) (hG : T₂ ^ 3 * G₁ ≤ G₂) :
    (N : ℝ) * e₁ + e₂ / 2 ≤ 1 / 10 ∧ 3600 * (N : ℝ) * e₁ ≤ e₂ ∧ (N : ℝ) ≤ Real.exp T₂ ∧
      (50 * extension_set_of_finset * (N : ℝ) ^ 2 * T₂) ^ 2 * G₁ ≤ G₂ ∧ (T₂ ^ 5)⁻¹ ≤ 1 ∧
      1000 * (d : ℝ) ^ 2 * e₁ * T₂ ^ 2 ≤ (T₂ ^ 5)⁻¹ ∧ extension_set_of_finset ≤ T₂ := by
  have pol_110 : (1:ℝ) ≤ T := by linarith
  have h_loc_13441 : (1:ℝ) ≤ T₂ := by rw [hT₂]; exact one_le_pow₀ pol_110
  have h_loc_17591 : (0:ℝ) < T₂ := by linarith
  have h_le_6991 : T ^ 23 ≤ T₂ := by rw [hT₂]; exact pow_le_pow_right₀ pol_110 (by norm_num)
  have continuous_matrix_eq_2 : T ^ 5 ≤ T ^ 23 := pow_le_pow_right₀ pol_110 (by norm_num)
  have polynomial_relation_iff : T ^ 2 ≤ T ^ 23 := pow_le_pow_right₀ pol_110 (by norm_num)
  have integral_base_eq : T ^ 4 ≤ T ^ 23 := pow_le_pow_right₀ pol_110 (by norm_num)
  have h_le_4992 : (10000:ℝ) ≤ T ^ 2 := by nlinarith
  have h_loc_14738 : (10000:ℝ) ≤ T₂ := by linarith
  have lie_103 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have has_matrix_derivative_at_ratio : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have h_loc_17465 : (N:ℝ) ≤ T₂ := hN.trans (continuous_matrix_eq_2.trans h_le_6991)
  have h_loc_9398 : 0 ≤ e₂ := by rw [he₂]; positivity
  have h_le_3985 : 0 ≤ e₁ := by rw [he₁]; positivity
  have h_ne_zero_325 : (0:ℝ) < T₂ ^ 10 := by positivity
  have h_loc_17232 : e₁ = e₂ * (T₂ ^ 10)⁻¹ := by rw [he₁, he₂, pow_add, mul_inv]
  have h_le_7343 : T₂ ^ 2 ≤ T₂ ^ 10 := pow_le_pow_right₀ h_loc_13441 (by norm_num)
  have exists_root_action_scalar : 3600 * (N:ℝ) ≤ T₂ ^ 10 := by
    have h1 : 3600 * (N:ℝ) ≤ T₂ * T₂ := mul_le_mul (by linarith) h_loc_17465 lie_103 h_loc_17591.le
    have h2 : T₂ * T₂ = T₂ ^ 2 := by ring
    linarith
  have g2 : 3600 * (N:ℝ) * e₁ ≤ e₂ := by
    have h := (div_le_one h_ne_zero_325).2 exists_root_action_scalar
    calc 3600 * (N:ℝ) * e₁ = (3600 * (N:ℝ) / T₂ ^ 10) * e₂ := by rw [h_loc_17232]; ring
      _ ≤ 1 * e₂ := mul_le_mul_of_nonneg_right h h_loc_9398
      _ = e₂ := one_mul _
  have h_le_3890 : e₂ ≤ 1 / 100 := h_arg_4721.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hNe : 0 ≤ (N:ℝ) * e₁ := mul_nonneg lie_103 h_le_3985
  have h_loc_24544 : 3600 * ((N:ℝ) * e₁) ≤ e₂ := by rw [← mul_assoc]; exact g2
  have h_loc_1976 : extension_set_of_finset ^ 2 ≤ T := by
    rcases le_total (extension_set_of_finset ^ 2) 1 with h | h
    · linarith
    · calc extension_set_of_finset ^ 2 ≤ (extension_set_of_finset ^ 2) ^ 5 := le_self_pow₀ h (by norm_num)
        _ = extension_set_of_finset ^ 10 := by ring
        _ ≤ T := extension_size_le
  have polynomial_relations : (N:ℝ) ^ 4 ≤ (T ^ 5) ^ 4 := pow_le_pow_left₀ lie_103 hN 4
  have h_loc_15676 : 2500 * extension_set_of_finset ^ 2 * (N:ℝ) ^ 4 ≤ T₂ := by
    have h1 : 2500 * extension_set_of_finset ^ 2 ≤ T ^ 2 * T := mul_le_mul (by linarith) h_loc_1976 (sq_nonneg _) (by positivity)
    have h2 : 2500 * extension_set_of_finset ^ 2 * (N:ℝ) ^ 4 ≤ T ^ 2 * T * (T ^ 5) ^ 4 :=
      mul_le_mul h1 polynomial_relations (by positivity) (by positivity)
    have h3 : T ^ 2 * T * (T ^ 5) ^ 4 = T ^ 23 := by ring
    linarith
  have has_deriv_at_linear_mul_difference : (d:ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ has_matrix_derivative_at_ratio hd 2
  have h_loc_21473 : 1000 * (d:ℝ) ^ 2 ≤ T₂ ^ 3 := by
    have h1 : 1000 * (d:ℝ) ^ 2 ≤ T ^ 2 * T ^ 2 := mul_le_mul (by linarith) has_deriv_at_linear_mul_difference (by positivity) (by positivity)
    have h2 : T ^ 2 * T ^ 2 = T ^ 4 := by ring
    have h3 : T₂ ≤ T₂ ^ 3 := by
      calc T₂ = T₂ ^ 1 := (pow_one _).symm
        _ ≤ T₂ ^ 3 := pow_le_pow_right₀ h_loc_13441 (by norm_num)
    linarith
  have h_le_5405 : e₁ ≤ (T₂ ^ 10)⁻¹ := by
    rw [he₁]; exact inv_anti₀ h_ne_zero_325 (pow_le_pow_right₀ h_loc_13441 (by omega))
  refine ⟨by linarith, g2, by linarith [Real.add_one_le_exp T₂], ?_, ?_, ?_, ?_⟩
  · calc (50 * extension_set_of_finset * (N:ℝ) ^ 2 * T₂) ^ 2 * G₁ = (2500 * extension_set_of_finset ^ 2 * (N:ℝ) ^ 4) * (T₂ ^ 2 * G₁) := by ring
      _ ≤ T₂ * (T₂ ^ 2 * G₁) := mul_le_mul_of_nonneg_right h_loc_15676 (by positivity)
      _ = T₂ ^ 3 * G₁ := by ring
      _ ≤ G₂ := hG
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ h_loc_13441)
  · have step : 1000 * (d:ℝ) ^ 2 * e₁ ≤ T₂ ^ 3 * (T₂ ^ 10)⁻¹ :=
      mul_le_mul h_loc_21473 h_le_5405 h_le_3985 (by positivity)
    have heq : T₂ ^ 3 * (T₂ ^ 10)⁻¹ * T₂ ^ 2 = (T₂ ^ 5)⁻¹ := by
      field_simp
    calc 1000 * (d:ℝ) ^ 2 * e₁ * T₂ ^ 2 ≤ T₂ ^ 3 * (T₂ ^ 10)⁻¹ * T₂ ^ 2 :=
          mul_le_mul_of_nonneg_right step (by positivity)
      _ = (T₂ ^ 5)⁻¹ := heq
  · rcases le_total extension_set_of_finset 1 with h | h
    · linarith
    · nlinarith

end com_125.Field.Quantitative_1.subspace_bound_condition.FiltrationBreakpoints.FinitePlaceMeasure_2
