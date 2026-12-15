module
public import P.ArithmeticFunctionFamily_M65123
public import P.HypersurfaceStabilizerCondition_M77118
public import P.LargeDegreePowerBounds_M82121
public import P.LocalComponentLifting_M51577

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field.Quantitative_1
open com_125.Field

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

def galois_degree_bound (Y : ℕ) (S : ℝ) : ℕ := ⌊w.card_root_scale Y * S⁻¹ ^ 200⌋₊

def galois_error_bound_1 (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  4 * LogarithmicScaleBounds_1.hypersurface_stabilizer_condition P n N' +
    4 * (Fintype.card w.D : ℝ) * (8 * w.extension_set_of_finset ^ 7 * S⁻¹ ^ 200 + (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N'))

def galois_error_bound (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  2 * int_to_lex_product (w.galois_error_bound_1 S P n Y N') (2 * Real.log ((Y : ℝ) * w.integral_size_bound Y N') + 2)

def galois_growth_bound (Y : ℕ) (S : ℝ) : ℝ :=
  (Fintype.card w.D : ℝ) * w.extension_set_of_finset * S⁻¹ ^ 300 * w.card_root_scale Y / w.galois_degree_bound Y S

set_option maxHeartbeats 800000 in
theorem field_degree_scale_bound {S t : ℝ} {k Y N' n P : ℕ} (hS : 100 ≤ S) (hc : w.extension_set_of_finset ^ 10 ≤ S)
    (hc1 : 100 ≤ w.extension_set_of_finset) (exists_normalized_moment_derivative : 1 ≤ Fintype.card w.D) (hd : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset)
    (ht : S ^ (300 * Fintype.card w.D) ≤ t) (hk : S ^ (300 * Fintype.card w.D) ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ (300 * Fintype.card w.D) ≤ Y) (h_loc_19448 : Y < P)
    (h_arg_5399 : (P : ℝ) ≤ Y * (1 + (S ^ (300 * Fintype.card w.D))⁻¹))
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N')
    (hlq : (Fintype.card w.D : ℝ) * Real.log ((Y : ℝ) * N') ≤ S / 2) :
    ((n : ℝ) ≤ S ∧ n * Real.log P ≤ S ∧ 1 ≤ t ∧ 3 ≤ k ∧ (k : ℝ) * t ≤ P ∧ Y ≤ P ∧
      Real.sqrt (2 * Real.log ((Y : ℝ) * w.integral_size_bound Y N')) + 1 ≤ S) ∧
    (1 ≤ w.galois_degree_bound Y S ∧ k ≤ w.galois_degree_bound Y S ∧ 2 * w.galois_degree_bound Y S ^ Fintype.card w.D + k + 1 ≤ P ∧
      3 * w.extension_set_of_finset ^ 2 * w.galois_degree_bound Y S ≤ w.card_root_scale Y ∧ (2 * w.extension_set_of_finset ^ 3 * w.galois_degree_bound Y S) ^ Fintype.card w.D < P ∧ 2 * w.extension_set_of_finset * w.card_root_scale Y ≤ (Y : ℝ) ^ 2 ∧
      (S ^ (300 * Fintype.card w.D))⁻¹ ≤ S⁻¹ ^ 300) ∧
    (2 ≤ Y ∧ 2 ≤ N' ∧ S ^ 5 ≤ (Y : ℝ)) ∧
    (P ^ n ≤ N' ∧ P ^ (n + 1) ≤ Y * N' ∧ 0 ≤ LogarithmicScaleBounds_1.hypersurface_stabilizer_condition P n N' ∧ LogarithmicScaleBounds_1.hypersurface_stabilizer_condition P n N' ≤ 1 / 8 ∧
      LogarithmicScaleBounds_1.hypersurface_stabilizer_condition P n N' ≤ S⁻¹ ^ 20 ∧ 0 ≤ w.galois_error_bound_1 S P n Y N' ∧ w.galois_error_bound_1 S P n Y N' ≤ S⁻¹ ^ 190 ∧
      w.galois_error_bound S P n Y N' ≤ S⁻¹ ^ 70) ∧
    (LogarithmicScaleBounds_1.exists_intertwining_equiv S P n N' ≤ (S⁻¹ ^ 30) ^ 2 / 4 ∧
      (S⁻¹ ^ 30) ^ 2 / 4 + 2 * w.galois_error_bound S P n Y N' + LogarithmicScaleBounds_1.sqrt_scaled_product_le_one S k ≤ (S⁻¹ ^ 30) ^ 2 ∧
      (S⁻¹ ^ 30) ^ 2 ≤ 1 ∧ S⁻¹ ^ 30 ≤ 1) ∧
    (0 ≤ w.galois_growth_bound Y S ∧ w.galois_growth_bound Y S ≤ S⁻¹ ^ 30) ∧
    (Real.sqrt (10 ^ 6 * S ^ 4 * (S⁻¹ ^ 30 + w.galois_growth_bound Y S + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / w.galois_degree_bound Y S)) ≤
        S⁻¹ ^ 8 / 2 ∧
      (k : ℝ) * (k + 1) / w.galois_degree_bound Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) := by
  have scaled_pairing_coeff_square_bound : w.galois_degree_bound Y S = ⌊w.card_root_scale Y * S⁻¹ ^ 200⌋₊ := rfl
  have h_loc_8968 : w.galois_error_bound_1 S P n Y N' = 4 * LogarithmicScaleBounds_1.hypersurface_stabilizer_condition P n N' +
      4 * (Fintype.card w.D : ℝ) * (8 * w.extension_set_of_finset ^ 7 * S⁻¹ ^ 200 + (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N')) := rfl
  have eη : w.galois_error_bound S P n Y N' = 2 * Real.sqrt (3 * w.galois_error_bound_1 S P n Y N' ^ ((3 : ℝ) / 4) +
      w.galois_error_bound_1 S P n Y N' * (2 * Real.log ((Y : ℝ) * w.integral_size_bound Y N') + 2)) := rfl
  have h_loc_2791 : w.galois_growth_bound Y S = (Fintype.card w.D : ℝ) * w.extension_set_of_finset * S⁻¹ ^ 300 * w.card_root_scale Y / w.galois_degree_bound Y S := rfl
  have leibniz_defect_le_1 : w.integral_size_bound Y N' = (Y * N') ^ Fintype.card w.D / Y := rfl
  have eval_append_rename_right : w.card_root_scale Y = (Y : ℝ) ^ ((Fintype.card w.D : ℝ)⁻¹) := by unfold FlatUltrafilterModel.card_root_scale; rw [one_div]
  generalize w.galois_error_bound S P n Y N' = η at *
  generalize w.galois_growth_bound Y S = ζ at *
  generalize w.galois_error_bound_1 S P n Y N' = τ at *
  generalize w.galois_degree_bound Y S = H at *
  generalize w.integral_size_bound Y N' = M at *
  generalize w.card_root_scale Y = r at *
  generalize w.extension_set_of_finset = c at *
  generalize Fintype.card w.D = d at *
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have has_matrix_derivative_at_ratio : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
  have h_ne_zero_1276 : d ≠ 0 := by omega
  have hSd : S ^ 300 ≤ S ^ (300 * d) := pow_le_pow_right₀ hS1 (by omega)
  have ht' : S ^ 300 ≤ t := hSd.trans ht
  have hk' : S ^ 300 ≤ (k : ℝ) := hSd.trans hk
  have analytic_condition_12 : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have val_151 : (1 : ℝ) ≤ k := by linarith
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by linarith
  have h_le_2092 : (1 : ℝ) ≤ k * t := one_le_mul_of_one_le_of_one_le val_151 mem_base_of_mem_dvr_localizations
  have hY' : ((k : ℝ) * t) ^ 300 ≤ Y := (pow_le_pow_right₀ h_le_2092 (by omega)).trans hY
  have h_loc_16552 : (S ^ (300 * d))⁻¹ ≤ S⁻¹ ^ 300 := by
    rw [inv_pow]; exact inv_anti₀ (by positivity) hSd
  have h_loc_16596 : (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300) :=
    h_arg_5399.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have h_le_6454 : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ h_le_2092) hY'
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ (Y : ℝ) * N' := le_trans (one_le_pow₀ (by linarith)) hq
  have hle_124 : 0 ≤ Real.log ((Y : ℝ) * N') := Real.log_nonneg tangent_size_one_of_height_axioms
  have h_loc_5769 : Real.log ((Y : ℝ) * N') ≤ S / 2 := le_trans (le_mul_of_one_le_left hle_124 has_matrix_derivative_at_ratio) hlq
  obtain ⟨⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations, -⟩, -, ⟨h_loc_17551, h_loc_19949, -, h_le_5339⟩, ⟨h_arg_1913, h_arg_91, h_arg_11867, h_arg_9158, h_arg_683, -, -⟩,
    ⟨h_arg_5092, -, h_arg_809, h_arg_4402⟩, -, -⟩ := LogarithmicScaleBounds_1.nearby_prime_power_bound hS ht' hk' hY' h_loc_19448 h_loc_16596 hq h_loc_5769
  obtain ⟨u, hu⟩ : ∃ u : ℝ, S⁻¹ = u := ⟨_, rfl⟩
  rw [hu] at h_loc_16552 h_loc_16596 h_arg_683 h_arg_5092 h_arg_809 h_arg_4402 scaled_pairing_coeff_square_bound h_loc_8968 h_loc_2791 ⊢
  have h_ne_zero_275 : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b => by
    rw [pow_add, mul_comm (u ^ b), ← mul_assoc, ← mul_pow, h_ne_zero_275, one_pow, one_mul]
  have h_loc_3490 : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    have := key 1 b; rwa [pow_one] at this
  have height_linear_forms_le : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have h_lt_1125 : ∀ m : ℕ, u ^ m ≤ 1 := fun m => pow_le_one₀ hu0.le (by linarith)
  have eval2_smul_of_is_homogeneous : ∀ m e : ℕ, u ^ (m + e) ≤ u ^ m * (1 / 100) ^ e := fun m e => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 e) (pow_nonneg hu0.le m)
  have hc0 : 0 ≤ c := by linarith
  have h_mem_621 : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have h_mem_842 : (d : ℝ) ≤ S := hd.trans h_mem_621
  obtain ⟨⟨evr_100, blm_100, def_100, par_102, polynomial_matrix_data_1, auxiliary_height_bound⟩, hle_101, h_loc_2998, h_loc_16199, hr0, h_le_8307⟩ :=
    RealSequence.large_degree_power_bounds hS hu hc hc1 exists_normalized_moment_derivative ht hk hY h_loc_19448 eval_append_rename_right scaled_pairing_coeff_square_bound
  have h_mem_1528 : (0 : ℝ) < Y := by linarith
  have h_loc_10197 : S ^ 800 * u ^ 800 = 1 := by have := key 800 0; rwa [zero_add, pow_zero] at this
  have h_loc_8865 : (k : ℝ) ^ 4 * S ^ 800 * u ^ 800 = (k : ℝ) ^ 4 := by rw [mul_assoc, h_loc_10197, mul_one]
  have h_loc_19297 := mul_le_mul_of_nonneg_right h_loc_2998 (pow_nonneg hu0.le 800)
  have h_loc_12612 : (Y : ℝ) < P := by exact_mod_cast h_loc_19448
  have hP0 : (0 : ℝ) < P := by linarith
  have hP2 : (P : ℝ) ≤ 2 * Y := by
    have := mul_le_mul_of_nonneg_left (show 1 + u ^ 300 ≤ 2 by linarith [h_lt_1125 300]) h_mem_1528.le
    linarith
  have h_lt_248 : (1 : ℝ) ≤ 2 * Y := by linarith
  have tan_101 : (0 : ℝ) < (Y : ℝ) * N' := by linarith
  have hN : (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) ≤ N' := by
    have e : (2 * (Y : ℝ)) ^ (n + 6) = (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) * Y := by ring
    have hq' := hq; rw [e, mul_comm (Y : ℝ) N'] at hq'
    exact le_of_mul_le_mul_right hq' h_mem_1528
  have h_loc_2759 : 2 * (Y : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by
    have := le_self_pow₀ h_le_6454 (show 5 ≠ 0 by norm_num); linarith
  have h_le_83 : (1 : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by linarith
  have h_loc_16779 : (1 : ℝ) ≤ (2 * (Y : ℝ)) ^ n := one_le_pow₀ h_lt_248
  have h_mem_1963 : (P : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ hP0.le hP2 n
  have lie_103 : (0 : ℝ) < N' := by
    have := le_trans (le_mul_of_one_le_left (by positivity) h_loc_16779) hN; linarith
  have h_mem_1021 : 1 ≤ (Y : ℝ) * u ^ 1000 := by
    have e : S ^ 1000 * u ^ 1000 = 1 := by have := key 1000 0; rwa [zero_add, pow_zero] at this
    have := mul_le_mul_of_nonneg_right h_le_8307 (pow_nonneg hu0.le 1000)
    linarith
  have h_le_1131 : LogarithmicScaleBounds_1.hypersurface_stabilizer_condition P n N' ≤ u ^ 1000 := by
    unfold LogarithmicScaleBounds_1.hypersurface_stabilizer_condition
    rw [div_le_iff₀ lie_103]
    have e2 := mul_le_mul h_loc_2759 h_mem_1963 (by positivity) (by positivity)
    have spe_100 := mul_le_mul_of_nonneg_right hN (pow_nonneg hu0.le 1000)
    calc 2 * (P : ℝ) ^ n ≤ 2 * (P : ℝ) ^ n * (Y * u ^ 1000) :=
          le_mul_of_one_le_right (by positivity) h_mem_1021
      _ = 2 * Y * P ^ n * u ^ 1000 := by ring
      _ ≤ 64 * Y ^ 5 * (2 * Y) ^ n * u ^ 1000 := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ u ^ 1000 * N' := by linarith
  have double_block_equiv_1 : (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') ≤ u ^ 1000 := by
    rw [div_le_iff₀ tan_101]
    have e1 : (P : ℝ) ^ (n + 1) ≤ (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) := by
      rw [pow_succ]
      exact mul_le_mul h_mem_1963 (by linarith) (by positivity) (by positivity)
    have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_left h_mem_1021 lie_103.le
    linarith
  have h_le_5587 : Y * M ≤ (Y * N') ^ d := by rw [leibniz_defect_le_1]; exact Nat.mul_div_le _ _
  have h_le_2254 : Real.log ((Y : ℝ) * M) ≤ S / 2 := by
    have hc' : (Y : ℝ) * M ≤ ((Y : ℝ) * N') ^ d := by exact_mod_cast h_le_5587
    rcases (show (0 : ℝ) ≤ Y * M by positivity).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; linarith
    · calc Real.log ((Y : ℝ) * M) ≤ Real.log (((Y : ℝ) * N') ^ d) := Real.log_le_log hpos hc'
        _ = d * Real.log ((Y : ℝ) * N') := Real.log_pow _ _
        _ ≤ S / 2 := hlq
  obtain ⟨h_le_4907, h_le_8485, hη⟩ := RealSequence.power_scale_comparison_1 hS hu hc hc1 hd h_arg_11867 h_le_1131 (by positivity) double_block_equiv_1 h_le_2254 h_loc_8968 eη
  have hki : (k : ℝ)⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) hk'
  have hti : t⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) ht'
  have h_loc_17384 : LogarithmicScaleBounds_1.sqrt_scaled_product_le_one S k ≤ 20 * u ^ 298 := by
    unfold LogarithmicScaleBounds_1.sqrt_scaled_product_le_one
    have e : S ^ 2 * u ^ 300 = u ^ 298 := key 2 298
    have := mul_le_mul_of_nonneg_left hki (sq_nonneg S)
    linarith
  have prime_measure_eq_1 : 0 ≤ ζ := by
    rw [h_loc_2791]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hc0)
      (pow_nonneg hu0.le _)) hr0) (Nat.cast_nonneg _)
  have hζ : ζ ≤ u ^ 30 := by
    rw [h_loc_2791, div_le_iff₀ (by linarith)]
    have hdc : (d : ℝ) * c ≤ S ^ 2 := by rw [sq]; exact mul_le_mul h_mem_842 h_mem_621 hc0 hS0.le
    have h_loc_23000 : (d : ℝ) * c * u ^ 100 ≤ u ^ 98 := by
      have := mul_le_mul_of_nonneg_right hdc (pow_nonneg hu0.le 100)
      have e : S ^ 2 * u ^ 100 = u ^ 98 := key 2 98
      linarith
    have e1 : (d : ℝ) * c * u ^ 300 * r = ((d : ℝ) * c * u ^ 100) * (r * u ^ 200) := by ring
    have e2 := mul_le_mul h_loc_23000 h_loc_16199 (mul_nonneg hr0 (pow_nonneg hu0.le _)) (pow_nonneg hu0.le _)
    have spe_100 := height_linear_forms_le 31 98 (by norm_num)
    have finite_prime_condition_of_max_valuation_diff : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := eval2_smul_of_is_homogeneous 30 1
    have integral_polynomial_hypothesis_of_aux_conditions : 2 * u ^ 98 * H ≤ u ^ 30 * H :=
      mul_le_mul_of_nonneg_right (by have := pow_pos hu0 30; linarith) (by linarith)
    rw [e1]; linarith
  have prime_measure_eq_4 : (k : ℝ) ^ 3 / H ≤ 2 * u ^ 800 := by
    rw [div_le_iff₀ (by linarith)]
    have spe_100 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ val_151 (by norm_num)
    linarith
  have h_loc_4573 : Real.sqrt (10 ^ 6 * S ^ 4 * (u ^ 30 + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H)) ≤
      u ^ 8 / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsum : u ^ 30 + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H ≤ 3 * u ^ 30 := by
      have e1 := height_linear_forms_le 31 300 (by norm_num)
      have e2 := height_linear_forms_le 31 800 (by norm_num)
      have spe_100 : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := eval2_smul_of_is_homogeneous 30 1
      have finite_prime_condition_of_max_valuation_diff := pow_pos hu0 30
      linarith
    have e : S ^ 4 * u ^ 30 = u ^ 26 := key 4 26
    have e2 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 10 ^ 6 * S ^ 4 by positivity)
    have spe_100 : u ^ 26 ≤ u ^ 16 * (1 / 100) ^ 10 := eval2_smul_of_is_homogeneous 16 10
    have finite_prime_condition_of_max_valuation_diff := pow_pos hu0 16
    have integral_polynomial_hypothesis_of_aux_conditions : (u ^ 8 / 2) ^ 2 = u ^ 16 / 4 := by ring
    rw [integral_polynomial_hypothesis_of_aux_conditions]
    linarith
  have h_loc_16987 : (k : ℝ) * (k + 1) / H * (20 * S ^ 2) ≤ u ^ 8 / 2 := by
    have h_le_515 : (k : ℝ) * (k + 1) / H ≤ 4 * u ^ 800 := by
      rw [div_le_iff₀ (by linarith)]
      have spe_100 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ val_151 (by norm_num)
      have finite_prime_condition_of_max_valuation_diff : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ val_151 (by norm_num)
      linarith
    have e : S ^ 2 * u ^ 800 = u ^ 798 := key 2 798
    have e1 := mul_le_mul_of_nonneg_right h_le_515 (show (0 : ℝ) ≤ 20 * S ^ 2 by positivity)
    have e2 := height_linear_forms_le 10 798 (by norm_num)
    have spe_100 : u ^ 10 ≤ u ^ 8 * (1 / 100) ^ 2 := eval2_smul_of_is_homogeneous 8 2
    have finite_prime_condition_of_max_valuation_diff := pow_pos hu0 8
    linarith
  refine ⟨⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations, ?_⟩, ⟨evr_100, blm_100, def_100, par_102, polynomial_matrix_data_1, auxiliary_height_bound, h_loc_16552⟩, ⟨h_loc_17551, h_loc_19949, h_le_5339⟩,
    ⟨h_arg_1913, h_arg_91, h_arg_11867, h_arg_9158, h_arg_683, h_le_4907, h_le_8485, ?_⟩, ⟨h_arg_5092, ?_, h_arg_809, h_arg_4402⟩, ⟨prime_measure_eq_1, hζ⟩, h_loc_4573, h_loc_16987⟩
  · have e : Real.sqrt (2 * Real.log ((Y : ℝ) * M)) ≤ S - 1 := by
      rw [Real.sqrt_le_iff]
      have e1 : (S - 1) ^ 2 - S = (S - 3) * S + 1 := by ring
      have e2 : 0 ≤ (S - 3) * S := mul_nonneg (by linarith) hS0.le
      exact ⟨by linarith, by linarith⟩
    linarith
  · have e : u ^ 73 ≤ u ^ 70 * (1 / 100) ^ 3 := eval2_smul_of_is_homogeneous 70 3; have := pow_pos hu0 70
    linarith
  · have e1 := height_linear_forms_le 61 73 (by norm_num)
    have e2 := height_linear_forms_le 61 298 (by norm_num)
    have spe_100 : u ^ 61 ≤ u ^ 60 * (1 / 100) ^ 1 := eval2_smul_of_is_homogeneous 60 1
    have integral_polynomial_hypothesis_of_aux_conditions : (u ^ 30) ^ 2 = u ^ 60 := by ring
    have eval_zero_combination_eq_sq := pow_pos hu0 60
    rw [integral_polynomial_hypothesis_of_aux_conditions]
    linarith

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
