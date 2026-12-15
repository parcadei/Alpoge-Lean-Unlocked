module
public import P.HypersurfaceStabilizerCondition_M77118

@[expose] public section

noncomputable section
namespace com_125.Field.Quantitative_1.RealSequence

theorem large_degree_power_bounds {S t u c r : ℝ} {k Y P d H : ℕ} (hS : 100 ≤ S) (hu : S⁻¹ = u) (hc : c ^ 10 ≤ S)
    (hc1 : 100 ≤ c) (exists_normalized_moment_derivative : 1 ≤ d) (ht : S ^ (300 * d) ≤ t) (hk : S ^ (300 * d) ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ (300 * d) ≤ Y) (h_loc_19448 : Y < P) (eval_append_rename_right : r = (Y : ℝ) ^ ((d : ℝ)⁻¹))
    (scaled_pairing_coeff_square_bound : H = ⌊r * u ^ 200⌋₊) :
    (1 ≤ H ∧ k ≤ H ∧ 2 * H ^ d + k + 1 ≤ P ∧ 3 * c ^ 2 * (H : ℝ) ≤ r ∧
      (2 * c ^ 3 * (H : ℝ)) ^ d < P ∧ 2 * c * r ≤ (Y : ℝ) ^ 2) ∧
      (1 : ℝ) ≤ H ∧ (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * H ∧ r * u ^ 200 ≤ 2 * H ∧ 0 ≤ r ∧ S ^ 1000 ≤ Y := by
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
  have h_le_6454 : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ h_le_2092) hY
  have h_ne_zero_275 : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have commutator_of_weight_vector : ∀ a b : ℕ, S ^ (b + a) * u ^ a = S ^ b := fun a b => by
    rw [pow_add, mul_assoc, ← mul_pow, h_ne_zero_275, one_pow, mul_one]
  have h_loc_3490 : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    rw [pow_add, pow_one, mul_comm (u ^ b), ← mul_assoc, h_ne_zero_275, one_mul]
  have height_linear_forms_le : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have hc0 : 0 ≤ c := by linarith
  have h_mem_621 : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have nor_101 : c ^ 2 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 10)).trans hc
  have h_loc_11054 : (0 : ℝ) ≤ k * t := by linarith
  have prime_condition_of_integral_matrix : S ^ 600 ≤ (k : ℝ) * t := by
    have e : S ^ 600 = S ^ 300 * S ^ 300 := by rw [← pow_add]
    rw [e]; exact mul_le_mul hk' ht' (by positivity) (by positivity)
  have h_loc_3690 : ((k : ℝ) * t) ^ 300 ≤ r := by
    have e : (((k : ℝ) * t) ^ 300) ^ d ≤ Y := by rw [← pow_mul]; exact hY
    rw [eval_append_rename_right]
    calc ((k : ℝ) * t) ^ 300 = ((((k : ℝ) * t) ^ 300) ^ d) ^ ((d : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (pow_nonneg h_loc_11054 _) h_ne_zero_1276).symm
      _ ≤ (Y : ℝ) ^ ((d : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg (pow_nonneg h_loc_11054 _) _) e (by positivity)
  have h_loc_12364 : r ≤ Y := by
    rw [eval_append_rename_right]
    calc (Y : ℝ) ^ ((d : ℝ)⁻¹) ≤ (Y : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h_le_6454 (inv_le_one_of_one_le₀ has_matrix_derivative_at_ratio)
      _ = Y := Real.rpow_one _
  have hrd : r ^ d = Y := by rw [eval_append_rename_right]; exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) h_ne_zero_1276
  have hr0 : 0 ≤ r := by rw [eval_append_rename_right]; positivity
  have hrk : (k : ℝ) ^ 4 * S ^ 1000 ≤ r := by
    have e1 : (k : ℝ) ^ 4 ≤ ((k : ℝ) * t) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) mem_base_of_mem_dvr_localizations) 4
    have e2 : S ^ 1000 ≤ ((k : ℝ) * t) ^ 296 :=
      calc S ^ 1000 ≤ S ^ (600 * 296) := pow_le_pow_right₀ hS1 (by norm_num)
        _ = (S ^ 600) ^ 296 := pow_mul S 600 296
        _ ≤ ((k : ℝ) * t) ^ 296 := pow_le_pow_left₀ (by positivity) prime_condition_of_integral_matrix 296
    calc (k : ℝ) ^ 4 * S ^ 1000 ≤ ((k : ℝ) * t) ^ 4 * ((k : ℝ) * t) ^ 296 :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = ((k : ℝ) * t) ^ 300 := by rw [← pow_add]
      _ ≤ r := h_loc_3690
  have h_le_8537 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ val_151 (by norm_num)
  have h_loc_24922 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ val_151
  have h_le_1003 : S ≤ S ^ 1000 := le_self_pow₀ hS1 (by norm_num)
  have h_loc_3111 : S ^ 1000 ≤ r := le_trans (le_mul_of_one_le_left (by positivity) h_loc_24922) hrk
  have h_le_8307 : S ^ 1000 ≤ Y := h_loc_3111.trans h_loc_12364
  have h_mem_1528 : (0 : ℝ) < Y := by linarith
  have h_loc_23163 : 100 * (k : ℝ) ≤ Y := by
    have := mul_le_mul h_le_8537 (show (100 : ℝ) ≤ S ^ 1000 by linarith) (by norm_num) (by positivity)
    linarith
  have hh : (k : ℝ) ^ 4 * S ^ 800 ≤ r * u ^ 200 := by
    have e2 : S ^ 1000 * u ^ 200 = S ^ 800 := commutator_of_weight_vector 200 800
    calc (k : ℝ) ^ 4 * S ^ 800 = (k : ℝ) ^ 4 * S ^ 1000 * u ^ 200 := by rw [mul_assoc, e2]
      _ ≤ r * u ^ 200 := mul_le_mul_of_nonneg_right hrk (pow_nonneg hu0.le 200)
  have h_loc_5347 : (100 : ℝ) ≤ S ^ 800 := le_trans hS (le_self_pow₀ hS1 (by norm_num))
  have h_loc_10085 : (k : ℝ) ^ 4 * 100 ≤ (k : ℝ) ^ 4 * S ^ 800 :=
    mul_le_mul_of_nonneg_left h_loc_5347 (by positivity)
  have h_loc_110 : (100 : ℝ) ≤ r * u ^ 200 := by linarith
  have hH : (H : ℝ) ≤ r * u ^ 200 := by
    rw [scaled_pairing_coeff_square_bound]; exact Nat.floor_le (mul_nonneg hr0 (pow_nonneg hu0.le _))
  have h_le_7456 : r * u ^ 200 < (H : ℝ) + 1 := by rw [scaled_pairing_coeff_square_bound]; exact Nat.lt_floor_add_one _
  have hle_101 : (1 : ℝ) ≤ H := by linarith
  have h_loc_2998 : (k : ℝ) ^ 4 * S ^ 800 ≤ 2 * H := by linarith
  have h_loc_20960 : (H : ℝ) ^ d ≤ Y * u ^ 200 :=
    calc (H : ℝ) ^ d ≤ (r * u ^ 200) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hH d
      _ = r ^ d * u ^ (200 * d) := by rw [mul_pow, ← pow_mul]
      _ = Y * u ^ (200 * d) := by rw [hrd]
      _ ≤ Y * u ^ 200 := mul_le_mul_of_nonneg_left (height_linear_forms_le 200 (200 * d) (by omega)) h_mem_1528.le
  have h_le_4897 : u ^ 200 ≤ 1 / 100 := by
    have := height_linear_forms_le 1 200 (by norm_num); rw [pow_one] at this; linarith
  have evr_100 : 1 ≤ H := by exact_mod_cast hle_101
  have blm_100 : k ≤ H := by rw [scaled_pairing_coeff_square_bound]; apply Nat.le_floor; linarith
  have def_100 : 2 * H ^ d + k + 1 ≤ P := by
    have h_le_7437 : Y + 1 ≤ P := h_loc_19448
    have h_loc_23976 : (Y : ℝ) + 1 ≤ P := by exact_mod_cast h_le_7437
    have e1 := mul_le_mul_of_nonneg_left h_le_4897 h_mem_1528.le
    exact_mod_cast (show 2 * (H : ℝ) ^ d + k + 1 ≤ P by linarith)
  have par_102 : 3 * c ^ 2 * (H : ℝ) ≤ r := by
    have e1 : c ^ 2 * (H : ℝ) ≤ S * (r * u ^ 200) := mul_le_mul nor_101 hH (Nat.cast_nonneg _) hS0.le
    have e : S * u ^ 200 = u ^ 199 := h_loc_3490 199
    have e2 : S * (r * u ^ 200) = r * u ^ 199 := by rw [← e]; ring
    have spe_100 : u ^ 199 ≤ 1 / 100 := by
      have := height_linear_forms_le 1 199 (by norm_num); rw [pow_one] at this; linarith
    have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_left spe_100 hr0
    linarith
  have auxiliary_height_bound : 2 * c * r ≤ (Y : ℝ) ^ 2 := by
    have h_le_950 : 2 * S ≤ S ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hS0.le
    have hS2 : S ^ 2 ≤ S ^ 1000 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_lt_1297 : 2 * c ≤ Y := by linarith
    calc 2 * c * r ≤ (Y : ℝ) * Y := mul_le_mul h_lt_1297 h_loc_12364 hr0 h_mem_1528.le
      _ = (Y : ℝ) ^ 2 := (sq _).symm
  have polynomial_matrix_data_1 : (2 * c ^ 3 * (H : ℝ)) ^ d < P := by
    have hc3 : c ^ 3 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 3 ≤ 10)).trans hc
    have e0 : 0 ≤ 2 * c ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hc0 3)
    have e1 : 2 * c ^ 3 * (H : ℝ) ≤ 2 * c ^ 3 * (r * u ^ 200) := mul_le_mul_of_nonneg_left hH e0
    have e2 : 2 * c ^ 3 * (r * u ^ 200) = 2 * c ^ 3 * u ^ 200 * r := by ring
    have e : S * u ^ 200 = u ^ 199 := h_loc_3490 199
    have spe_100 : 2 * c ^ 3 * u ^ 200 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hc3 (pow_nonneg hu0.le 200)
      have := height_linear_forms_le 1 199 (by norm_num); rw [pow_one] at this; linarith
    have finite_prime_condition_of_max_valuation_diff : 0 ≤ 2 * c ^ 3 * u ^ 200 := mul_nonneg e0 (pow_nonneg hu0.le _)
    calc (2 * c ^ 3 * (H : ℝ)) ^ d ≤ (2 * c ^ 3 * u ^ 200 * r) ^ d :=
          pow_le_pow_left₀ (mul_nonneg e0 (Nat.cast_nonneg _)) (e1.trans e2.le) d
      _ = (2 * c ^ 3 * u ^ 200) ^ d * r ^ d := mul_pow _ _ _
      _ ≤ 1 * r ^ d := mul_le_mul_of_nonneg_right (pow_le_one₀ finite_prime_condition_of_max_valuation_diff spe_100) (pow_nonneg hr0 _)
      _ = Y := by rw [one_mul, hrd]
      _ < P := by exact_mod_cast h_loc_19448
  exact ⟨⟨evr_100, blm_100, def_100, par_102, polynomial_matrix_data_1, auxiliary_height_bound⟩, hle_101, h_loc_2998, by linarith, hr0, h_le_8307⟩

theorem power_scale_comparison_1 {S u c τ η x₀ x₁ l : ℝ} {d : ℕ} (hS : 100 ≤ S) (hu : S⁻¹ = u) (hc : c ^ 10 ≤ S)
    (hc1 : 100 ≤ c) (hd : (d : ℝ) ≤ c) (h_loc_19828 : 0 ≤ x₀) (h0 : x₀ ≤ u ^ 1000) (hlo_156 : 0 ≤ x₁)
    (h1 : x₁ ≤ u ^ 1000) (hl : l ≤ S / 2) (h_loc_8968 : τ = 4 * x₀ + 4 * d * (8 * c ^ 7 * u ^ 200 + x₁))
    (eη : η = 2 * Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * (2 * l + 2))) :
    0 ≤ τ ∧ τ ≤ u ^ 190 ∧ η ≤ 4 * u ^ 73 := by
  have hS0 : 0 < S := by linarith
  have h_ne_zero_275 : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b => by
    rw [pow_add, mul_comm (u ^ b), ← mul_assoc, ← mul_pow, h_ne_zero_275, one_pow, one_mul]
  have h_loc_3490 : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    have := key 1 b; rwa [pow_one] at this
  have height_linear_forms_le : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have eval2_smul_of_is_homogeneous : ∀ m e : ℕ, u ^ (m + e) ≤ u ^ m * (1 / 100) ^ e := fun m e => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 e) (pow_nonneg hu0.le m)
  have hc0 : 0 ≤ c := by linarith
  have h_mem_621 : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have h_le_6282 : c ^ 7 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 7 ≤ 10)).trans hc
  have h_mem_842 : (d : ℝ) ≤ S := hd.trans h_mem_621
  have h_loc_24386 : 0 ≤ 8 * c ^ 7 * u ^ 200 + x₁ :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc0 7)) (pow_nonneg hu0.le 200)) hlo_156
  have h_le_4907 : 0 ≤ τ := by
    rw [h_loc_8968]; exact add_nonneg (by linarith) (mul_nonneg (by positivity) h_loc_24386)
  have hτ : τ ≤ 40 * u ^ 198 := by
    rw [h_loc_8968]
    have e1 : c ^ 7 * u ^ 200 ≤ S * u ^ 200 := mul_le_mul_of_nonneg_right h_le_6282 (pow_nonneg hu0.le _)
    have hX : 8 * c ^ 7 * u ^ 200 + x₁ ≤ 8 * S * u ^ 200 + u ^ 1000 := by linarith
    have h4 := mul_le_mul (show 4 * (d : ℝ) ≤ 4 * S by linarith) hX h_loc_24386 (by linarith)
    have e2 : 4 * S * (8 * S * u ^ 200 + u ^ 1000) = 32 * (S ^ 2 * u ^ 200) + 4 * (S * u ^ 1000) := by
      ring
    have spe_100 : S ^ 2 * u ^ 200 = u ^ 198 := key 2 198
    have finite_prime_condition_of_max_valuation_diff : S * u ^ 1000 = u ^ 999 := h_loc_3490 999
    have integral_polynomial_hypothesis_of_aux_conditions := height_linear_forms_le 198 999 (by norm_num)
    have eval_zero_combination_eq_sq := height_linear_forms_le 198 1000 (by norm_num)
    linarith
  have h_le_7998 : τ ≤ u ^ 196 := by
    have e : u ^ 198 ≤ u ^ 196 * (1 / 100) ^ 2 := eval2_smul_of_is_homogeneous 196 2; have := pow_pos hu0 196
    linarith
  have h_le_8485 : τ ≤ u ^ 190 := by
    have e : u ^ 198 ≤ u ^ 190 * (1 / 100) ^ 8 := eval2_smul_of_is_homogeneous 190 8; have := pow_pos hu0 190
    linarith
  have hrp : τ ^ ((3 : ℝ) / 4) ≤ u ^ 147 := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (u ^ 196) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_le_4907 h_le_7998 (by norm_num)
      _ = u ^ 147 := by
          rw [show u ^ 196 = (u ^ 49) ^ 4 by ring, ← Real.rpow_natCast (u ^ 49) 4,
            ← Real.rpow_mul (by positivity)]
          norm_num
          ring
  refine ⟨h_le_4907, h_le_8485, ?_⟩
  rw [eη]
  have hs : Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * (2 * l + 2)) ≤ 2 * u ^ 73 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by have := pow_pos hu0 73; linarith, ?_⟩
    have e1 : τ * (2 * l + 2) ≤ u ^ 196 * (S + 2) :=
      calc _ ≤ τ * (S + 2) := mul_le_mul_of_nonneg_left (by linarith) h_le_4907
        _ ≤ u ^ 196 * (S + 2) := mul_le_mul_of_nonneg_right h_le_7998 (by linarith)
    have e2 : S * u ^ 196 = u ^ 195 := h_loc_3490 195
    have spe_100 := height_linear_forms_le 148 195 (by norm_num)
    have finite_prime_condition_of_max_valuation_diff := height_linear_forms_le 148 196 (by norm_num)
    have integral_polynomial_hypothesis_of_aux_conditions : u ^ 148 ≤ u ^ 147 * (1 / 100) ^ 1 := eval2_smul_of_is_homogeneous 147 1
    have eval_zero_combination_eq_sq := height_linear_forms_le 146 147 (by norm_num)
    have h_loc_14860 : (2 * u ^ 73) ^ 2 = 4 * u ^ 146 := by ring
    rw [h_loc_14860]
    linarith
  linarith

end com_125.Field.Quantitative_1.RealSequence
