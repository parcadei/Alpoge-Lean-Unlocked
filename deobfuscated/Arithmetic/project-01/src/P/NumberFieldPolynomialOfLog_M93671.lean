import P.ShiftedPolynomialRelations_M75211

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
open NumberField Module w_arith.translated_modular_norm w_arith.AllDegreesForm_1

private lemma polynomial_le_scaled_fifth_power {q r : ℕ} (hr : 2 ≤ r) :
    (q : ℝ) ^ 2 + 6 * q + 2 * (r : ℝ) ^ 4 + 4 * r + 14 ≤ 27 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set s : ℝ := (q : ℝ) + r with hs
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : s ≤ s ^ 5 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 5 by norm_num)
  have h2 : s ^ 2 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h4 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h0 : 1 ≤ s ^ 5 := one_le_pow₀ hs1
  have rat_norm_inv_two_le_one : (q : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hq (by linarith) 2
  have h_loc_20398 : (r : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  linarith

private lemma log_weighted_sum_le_quintic_mul {q r : ℕ} (hr : 2 ≤ r) {H ℓ L Λ : ℝ} (hH : 0 ≤ H) (hΛ : 1 ≤ Λ)
    (hℓ : ℓ ≤ 2 * Λ) (hL : L ≤ Λ * (2 + Real.log (q + 1))) :
    H + Real.log (q + 1) + ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ + q * L + L ≤
      100 * ((q : ℝ) + r) ^ 5 * (H + Λ) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have exh_100 : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ ≤ ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * (2 * Λ) :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h2 : ((q : ℝ) + 1) * L ≤ ((q : ℝ) + 1) * (Λ * (2 + q)) :=
    mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) (by linarith)
  have h3 : (q : ℝ) ≤ q * Λ := le_mul_of_one_le_right hq hΛ
  have h4 := mul_le_mul_of_nonneg_left (polynomial_le_scaled_fifth_power (q := q) hr) (show 0 ≤ Λ by linarith)
  have hp : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h5 : H ≤ ((q : ℝ) + r) ^ 5 * H := le_mul_of_one_le_left hH hp
  have abv_100 : 0 ≤ ((q : ℝ) + r) ^ 5 * Λ := by positivity
  nlinarith

theorem number_field_polynomial_of_log (hC : shifted_polynomial_field_degree_condition) (hL : shifted_number_field_polynomial_relation) : number_field_poly_condition := by
  intro F _ _ q r K G H h N j z s₀ n₀ M hr hH h_le_5712 R
  obtain ⟨hD, hμ, h_le_6476, hΛ, h_loc_13970⟩ := hC F
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hℓ : 0 ≤ number_field_height_constant_1 F := Real.log_nonneg (by linarith)
  have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have h_lt_325 : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have h_le_2234 : Real.log ((finrank ℚ F : ℝ) + q + 1) ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have h_loc_6171 : Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) ≤ number_field_rank_parameter F * (2 + Real.log ((q : ℝ) + 1)) := by
    have exists_normalized_moment_derivative : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_natCast_nonneg (finrank ℚ F)]
    have h_le_4415 : 1 + Real.log (finrank ℚ F) ≤ number_field_rank_parameter F := by
      unfold number_field_rank_parameter
      linarith
    exact (h_loc_13970 q).trans (mul_le_mul_of_nonneg_right h_le_4415 (by linarith))
  have hE := log_weighted_sum_le_quintic_mul hr hH hΛ h_le_6476 h_loc_6171
  have ho : number_field_height_bound_3 q r F H = 100 * ((q : ℝ) + r) ^ 5 * (H + number_field_rank_parameter F) := rfl
  rw [← ho] at hE
  have h_le_7341 : 0 ≤ (q : ℝ) * number_field_height_constant_1 F := mul_nonneg hq hℓ
  have h_le_5088 : 0 ≤ (r : ℝ) * number_field_height_constant_1 F := mul_nonneg (by linarith) hℓ
  have h_le_4898 : 0 ≤ (r : ℝ) ^ 4 * number_field_height_constant_1 F := mul_nonneg (by positivity) hℓ
  have h_loc_433 : 0 ≤ (q : ℝ) * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := mul_nonneg hq h_lt_325
  have h_le_1001 : 0 ≤ number_field_height_bound_3 q r F H := by linarith
  have log_height_linear_family : 0 ≤ h := h_le_1001.trans h_le_5712
  have h_le_3097 : 0 ≤ (q : ℝ) * h := mul_nonneg hq log_height_linear_family
  have h_loc_22326 : 0 ≤ (q : ℝ) * number_field_height_bound_3 q r F H := mul_nonneg hq h_le_1001
  have h_le_4577 : 0 ≤ (K : ℝ) * h := mul_nonneg hK log_height_linear_family
  have h_le_1210 : 0 ≤ (K : ℝ) * number_field_height_bound_3 q r F H := mul_nonneg hK h_le_1001
  obtain ⟨h_ne_zero_861, h_le_7119, -⟩ := hL F (integral_polynomial_value j G z) (integral_polynomial_value j G z) R.value_ne_zero_iff_is_unit_at R.value_ne_zero_iff_is_unit_at
  have hY := R.value
  obtain ⟨hs₀, hn₀, hM⟩ := R.const
  obtain ⟨ha, hb, hna⟩ := R.point
  obtain ⟨hβ, hy⟩ := R.unit
  obtain ⟨h4, h5, abv_100, h_loc_9582, h_loc_102, hu⟩ := R.sizes
  have hφ := R.arithmetic_polynomial_spec
  have h_loc_20098 : lie_hom_of_commutator (z (.inl 2)) ≤ r * lie_hom_of_commutator (z (.inl 2)) :=
    le_mul_of_one_le_left (integer_invariant_nonneg _) (by linarith)
  have h_loc_20700 : lie_hom_of_commutator (z (.inl 0)) ≤ h + number_field_height_bound_3 q r F H := by linarith
  have h_le_8262 : (K : ℝ) * lie_hom_of_commutator (z (.inl 0)) ≤ K * (h + number_field_height_bound_3 q r F H) := mul_le_mul_of_nonneg_left h_loc_20700 hK
  have h_loc_20905 : h - number_field_height_bound_3 q r F H ≤ log_residue_norm (z (.inl 0)) := by linarith
  have h_ne_zero_472 : (K : ℝ) * (h - number_field_height_bound_3 q r F H) ≤ K * log_residue_norm (z (.inl 0)) := mul_le_mul_of_nonneg_left h_loc_20905 hK
  have h_loc_17003 : (r : ℝ) * lie_hom_of_commutator s₀ ≤ r * (2 * number_field_height_constant_1 F) := mul_le_mul_of_nonneg_left hs₀ (by linarith)
  have exi_122 : lie_hom_of_commutator (z (.inl 0)) ≤ (K + q + 1) * (h + number_field_height_bound_3 q r F H) := by linarith
  have evr_100 : lie_hom_of_commutator (z (.inl 1)) ≤ (K + q + 1) * (h + number_field_height_bound_3 q r F H) := by linarith
  have blm_100 : lie_hom_of_commutator (z (.inl 2)) ≤ (K + q + 1) * (h + number_field_height_bound_3 q r F H) := by linarith
  have def_100 : lie_hom_of_commutator (z (.inl 3)) ≤ (K + q + 1) * (h + number_field_height_bound_3 q r F H) := by linarith
  have ideal_polynomial_data : lie_hom_of_commutator (z (.inl 7)) ≤ (K + q + 1) * (h + number_field_height_bound_3 q r F H) := by linarith
  have par_102 : lie_hom_of_commutator (z (.inl 4)) ≤ (K + q + 1) * (h + number_field_height_bound_3 q r F H) := by linarith
  have auxiliary_height_bound : lie_hom_of_commutator (z (.inl 5)) ≤ (K + q + 1) * (h + number_field_height_bound_3 q r F H) := by linarith
  have polynomial_matrix_data_1 : lie_hom_of_commutator (z (.inl 6)) ≤ (K + q + 1) * (h + number_field_height_bound_3 q r F H) := by linarith
  have hlo_149 : lie_hom_of_commutator (z (.inl 8)) ≤ (K + q + 1) * (h + number_field_height_bound_3 q r F H) := by linarith
  have assemble_block_matrix : lie_hom_of_commutator (z (.inl 9)) ≤ (K + q + 1) * (h + number_field_height_bound_3 q r F H) := by linarith
  refine ⟨R.rel, R.lead, R.ne, ⟨by linarith, by linarith, by linarith, fun i => by linarith [R.coeff i]⟩,
    ⟨h_ne_zero_861, by linarith⟩, ⟨h_loc_20700, by linarith, h_loc_20905⟩, ⟨by linarith, by linarith⟩, by linarith [R.local_exponent_sum_sub_correction], ?_⟩
  rintro (i | i)
  · fin_cases i
    exacts [exi_122, evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data, hlo_149, assemble_block_matrix]
  · linarith [hu i]

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1
