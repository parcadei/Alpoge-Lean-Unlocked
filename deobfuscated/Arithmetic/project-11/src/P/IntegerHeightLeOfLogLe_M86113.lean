import P.EvalWeightedHomogeneousScale_M22802
import P.ModularSizeMulLe_M64882
import P.IntegerWeightMulLe_M93981

section

noncomputable section

namespace ExplicitBounds_1.NumberFieldIdeals_2

open _root_.NumberField Module
open Ari_102.Pri_101.PrimeSupport_2 (ex)

private theorem integer_height_le_of_log_le {n : ℤ} (hn : n ≠ 0) {B : ℝ} (h : Real.log |(n : ℝ)| ≤ B) :
    w_arith.derivation_finset_prod n ≤ B :=
  (int_log_eq_log_abs n hn).trans_le h

private theorem height_sum_bound_1 (a b c e f : ℤ) :
    w_arith.derivation_finset_prod (a * b * c * e * f) ≤ w_arith.derivation_finset_prod a + w_arith.derivation_finset_prod b + w_arith.derivation_finset_prod c + w_arith.derivation_finset_prod e + w_arith.derivation_finset_prod f := by
  linarith [integer_weight_mul_le_2 (a * b * c * e) f, integer_weight_mul_le_2 (a * b * c) e, integer_weight_mul_le_2 (a * b)
      c,
    integer_weight_mul_le_2 a b]

private theorem prod_pow_pred_ne_zero {F : Type} [Field F] [NumberField F] {r : ℕ}
    {u : Fin (r ^ 2 + 1) → 𝓞 F} (h : ∏ j, u j ^ ex r j ≠ 0) : ∏ j, u j ^ (ex r j - 1) ≠ 0 := by
  simp only [ne_eq, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, pow_eq_zero_iff',
    not_exists, not_and_or, not_not] at h ⊢
  exact fun j => (h j).imp id fun hj => by omega

theorem height_radical_finset_bound {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r) (δ : ℝ)
    (X : F) (R : IntegralCoefficientData F r) (hR : R.MultiplicativeMajorantFamily X)
    (weight_difference_bound : δ * AbcStatement_1.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement_1.ht X - AbcStatement_1.logarithmicRadical_1 X)
    (h_loc_15676 : (combined_polynomial_bound_1 (finrank ℚ F) r : ℝ) * w_arith.translated_modular_norm.number_field_log_bound F ≤ AbcStatement_1.ht X) :
    integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.c ≠ 0 ∧ integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.m ≠ 0 ∧
      finrank ℚ F * (AbcStatement_1.ht X - combined_polynomial_bound_1 (finrank ℚ F) r * w_arith.translated_modular_norm.number_field_log_bound F) ≤
        w_arith.derivation_finset_prod (Algebra.norm ℤ (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.c)) ∧
      finrank ℚ F * (w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients) + w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R
          w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122) + AbcStatement_1.ht X * (δ - 6 / r) -
          combined_polynomial_bound_1 (finrank ℚ F) r * w_arith.translated_modular_norm.number_field_log_bound F) ≤ w_arith.derivation_finset_prod (Algebra.norm ℤ (integral_presentation_values R
              w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_degree_map)) ∧
      w_arith.derivation_finset_prod (Algebra.norm ℤ (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_degree_map)) ≤ 10 * finrank ℚ F * AbcStatement_1.ht
          X := by
  obtain ⟨hna, hnb, hnc, hsa, qua_113, h_loc_3537⟩ := R.hn
  have hL : 1 ≤ w_arith.translated_modular_norm.number_field_log_bound F := one_le_field_log_bound F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h_mem_2272 : 2 * (r : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hr'
  have h_le_3348 : 0 ≤ (r : ℝ)⁻¹ := by positivity
  have h_loc_20398 : (r : ℝ) ≤ (r : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
  have hlo_173 : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 :=
    le_self_pow₀ (by linarith) (by norm_num)
  have hE : (integral_degree_bound_5 (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    simp [integral_degree_bound_5]
  have hC : (combined_polynomial_bound_1 (finrank ℚ F) r : ℝ) =
      100 * ((integral_degree_bound_5 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    simp [combined_polynomial_bound_1]
  have h_loc_22185 : (r : ℝ) * (finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F) ≤ (r : ℝ) ^ 4 * (finrank ℚ F *
      w_arith.translated_modular_norm.number_field_log_bound F) :=
    mul_le_mul_of_nonneg_right h_loc_20398 (by positivity)
  have h_loc_16310 : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * w_arith.translated_modular_norm.number_field_log_bound F := le_mul_of_one_le_right
      (by positivity) hL
  have h_le_6417 : (finrank ℚ F : ℝ) ≤ finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F := le_mul_of_one_le_right
      (by positivity) hL
  have h_le_7081 : 0 ≤ (finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * w_arith.translated_modular_norm.number_field_log_bound F) := by positivity
  have h_lt_1324 : (r : ℝ) * w_arith.translated_modular_norm.number_field_log_bound F ≤ (r : ℝ) ^ 4 * w_arith.translated_modular_norm.number_field_log_bound F :=
      mul_le_mul_of_nonneg_right h_loc_20398 (by positivity)
  have h_loc_21319 : 100 * ((finrank ℚ F : ℝ) + 1) * w_arith.translated_modular_norm.number_field_log_bound F ≤ integral_degree_bound_5 (finrank ℚ F) *
      w_arith.translated_modular_norm.number_field_log_bound F :=
    mul_le_mul_of_nonneg_right (by rw [hE]; linarith) (by linarith)
  have intermediate_field_matrix_2 : (combined_polynomial_bound_1 (finrank ℚ F) r : ℝ) * w_arith.translated_modular_norm.number_field_log_bound F = 100 * (integral_degree_bound_5 (finrank ℚ
      F) * w_arith.translated_modular_norm.number_field_log_bound F) +
      100 * (finrank ℚ F * ((r : ℝ) ^ 4 * w_arith.translated_modular_norm.number_field_log_bound F)) + 100 * ((r : ℝ) ^ 4 *
          w_arith.translated_modular_norm.number_field_log_bound F) := by
    rw [hC]; ring
  have hM₁ : R.integral_constant_1 ≠ 0 := by
    simp only [IntegralCoefficientData.integral_constant_1]; positivity
  have hμ : (R.eval_weighted_homogeneous_scale : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero h_loc_3537 hM₁)
  have h_loc_18298 : (R.eval_weighted_homogeneous_scale : 𝓞 F) * R.integral_constant_1 ≠ 0 := mul_ne_zero hμ (Int.cast_ne_zero.mpr hM₁)
  have zc : integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.c = (R.eval_weighted_homogeneous_scale : 𝓞 F) * R.integral_constant_1 * R.c := rfl
  have norm_sub_real_le_one_add_im : integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients =
      ((R.eval_weighted_homogeneous_scale * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
    have complex_linear_part_basis : (R.nonarchimedean_sum_le_one_mul : 𝓞 F) * R.a = R.pow_le_uniform_bound * R.a₂ := R.complex_linear_part_basis
    change (R.eval_weighted_homogeneous_scale : 𝓞 F) * R.pow_le_uniform_bound * R.first_integral_parameter = _
    simp only [IntegralCoefficientData.first_integral_parameter]; push_cast
    linear_combination (-((R.eval_weighted_homogeneous_scale : 𝓞 F) * R.ζ ^ r * (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r * R.nb * R.not_countable_image_ball)) * complex_linear_part_basis
  have analytic_action_of_algebraic_data : integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 =
      ((R.eval_weighted_homogeneous_scale * R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
    have antilinear_part_eq : (R.nb : 𝓞 F) * (R.c - R.a) = R.degree_height_bounds_of_power_le * R.b₂ := R.antilinear_part_eq
    change (R.eval_weighted_homogeneous_scale : 𝓞 F) * R.degree_height_bounds_of_power_le * R.second_integral_parameter = _
    simp only [IntegralCoefficientData.second_integral_parameter]; push_cast
    linear_combination (-((R.eval_weighted_homogeneous_scale : 𝓞 F) * R.ξ ^ r * (R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball)) * antilinear_part_eq
  have h_le_7514 : w_arith.derivation_finset_prod R.M₀ ≤ ((finrank ℚ F : ℝ) + integral_degree_bound_5 (finrank ℚ F)) * w_arith.translated_modular_norm.number_field_log_bound
      F :=
    integer_height_le_of_log_le h_loc_3537 (by linarith [hR.integer_ring_eq, hR.gcd])
  have h_le_1709 := integer_height_le_of_log_le hsa hR.integer_data_eq.1
  have lsb := integer_height_le_of_log_le qua_113 hR.integer_ring_data_1.1
  have h_le_305 := integer_height_le_of_log_le hna hR.uniform_bound_self_adjoint_integral_matrix.1
  have h_le_3002 := integer_height_le_of_log_le hnb hR.exists_subst_hom_preserving_constant.1
  have h_le_981 := integer_height_le_of_log_le hnc hR.sc.1
  have derivation_residue_add := mul_le_mul_of_nonneg_left h_le_1709 (Nat.cast_nonneg r)
  have h_loc_8118 := mul_le_mul_of_nonneg_left lsb (Nat.cast_nonneg r)
  have h_le_2220 : w_arith.derivation_finset_prod R.eval_weighted_homogeneous_scale ≤
      w_arith.derivation_finset_prod R.M₀ + w_arith.derivation_finset_prod (R.uniform_bound_self_adjoint_integral_matrix ^ r * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball) :=
    integer_weight_mul_le_2 _ _
  have h_loc_13323 := height_sum_bound_1 (R.uniform_bound_self_adjoint_integral_matrix ^ r) (R.exists_subst_hom_preserving_constant ^ r) R.nonarchimedean_sum_le_one_mul R.nb R.not_countable_image_ball
  have h_loc_15368 := integer_power_height_le R.uniform_bound_self_adjoint_integral_matrix r
  have h_loc_7021 := integer_power_height_le R.exists_subst_hom_preserving_constant r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((finrank ℚ F : ℝ) + integral_degree_bound_5 (finrank ℚ F)) * w_arith.translated_modular_norm.number_field_log_bound
      F +
      3 * r * finrank ℚ F * w_arith.translated_modular_norm.number_field_log_bound F + 6 * (r : ℝ) ^ 4 * finrank ℚ F *
          w_arith.translated_modular_norm.number_field_log_bound F := ⟨_, rfl⟩
  have local_bracket_compatibility : w_arith.derivation_finset_prod (R.eval_weighted_homogeneous_scale * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball) ≤ K := by
    have := height_sum_bound_1 R.eval_weighted_homogeneous_scale (R.exists_subst_hom_preserving_constant ^ r) R.nonarchimedean_sum_le_one_mul R.nb R.not_countable_image_ball
    linarith
  have padic_matrix_set_transform : w_arith.derivation_finset_prod (R.eval_weighted_homogeneous_scale * R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball) ≤ K := by
    have := height_sum_bound_1 R.eval_weighted_homogeneous_scale (R.uniform_bound_self_adjoint_integral_matrix ^ r) R.nonarchimedean_sum_le_one_mul R.nb R.not_countable_image_ball
    linarith
  have ha₀ : w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients) ≤ K + w_arith.translated_modular_norm.lie_hom_of_commutator (R.a * R.ζ ^ r) := by
    rw [norm_sub_real_le_one_add_im]; linarith [modular_size_mul_le ((R.eval_weighted_homogeneous_scale * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball : ℤ) : 𝓞 F)
      (R.a * R.ζ ^ r), log_height_int_cast (F := F) (R.eval_weighted_homogeneous_scale * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball)]
  have hb₀ : w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122) ≤ K + w_arith.translated_modular_norm.lie_hom_of_commutator ((R.c - R.a) * R.ξ ^ r) :=
      by
    rw [analytic_action_of_algebraic_data]; linarith [modular_size_mul_le ((R.eval_weighted_homogeneous_scale * R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball : ℤ) : 𝓞 F)
      ((R.c - R.a) * R.ξ ^ r), log_height_int_cast (F := F) (R.eval_weighted_homogeneous_scale * R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball)]
  have has_matrix_derivative_at_ratio : (finrank ℚ F : ℝ) ≠ 0 := by positivity
  have n746359 : (finrank ℚ F : ℝ) * w_arith.translated_modular_norm.lie_hom_of_commutator (R.a * R.ζ ^ r) ≤ log_residue_norm R.a + finrank ℚ F * (r *
      w_arith.translated_modular_norm.number_field_log_bound F) := by
    have := mul_le_mul_of_nonneg_left hR.integer_data_eq.2.1 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    rwa [mul_add, mul_div_cancel₀ _ has_matrix_derivative_at_ratio] at this
  have power_bounds_of_rank_le : (finrank ℚ F : ℝ) * w_arith.translated_modular_norm.lie_hom_of_commutator ((R.c - R.a) * R.ξ ^ r) ≤
      log_residue_norm (R.c - R.a) + finrank ℚ F * (r * w_arith.translated_modular_norm.number_field_log_bound F) := by
    have := mul_le_mul_of_nonneg_left hR.integer_ring_data_1.2.1 (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    rwa [mul_add, mul_div_cancel₀ _ has_matrix_derivative_at_ratio] at this
  have transform_germ_index : log_residue_norm R.a ≤ finrank ℚ F * (AbcStatement_1.ht X + w_arith.translated_modular_norm.number_field_log_bound F + (3 * finrank ℚ F +
      1)) :=
    (norm_le_finrank_mul _ hR.ha).2.trans (by gcongr; exact hR.bounded_aeval_int)
  have ub : log_residue_norm (R.c - R.a) ≤
      finrank ℚ F * (AbcStatement_1.ht X + w_arith.translated_modular_norm.number_field_log_bound F + (3 * finrank ℚ F + 1) + 1) :=
    (norm_le_finrank_mul _ hR.hb).2.trans (by gcongr; exact hR.map_polynomial_family_comp)
  have unit_of_sub_mem_nonunits : log_residue_norm R.c ≤ finrank ℚ F * (AbcStatement_1.ht X + w_arith.translated_modular_norm.number_field_log_bound F) :=
    (norm_le_finrank_mul _ R.hc).2.trans (by gcongr; exact hR.eval_eq_zero_of_aeval_eq_zero_of_indep)
  have hU : R.pow_le_uniform_bound ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.a₂) ?_
    rw [IntegralCoefficientData.pow_le_uniform_bound, ← R.complex_linear_part_basis]; exact mul_ne_zero (Int.cast_ne_zero.mpr hna) hR.ha
  have hV : R.degree_height_bounds_of_power_le ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.b₂) ?_
    rw [IntegralCoefficientData.degree_height_bounds_of_power_le, ← R.antilinear_part_eq]; exact mul_ne_zero (Int.cast_ne_zero.mpr hnb) hR.hb
  have hW : R.distinguished_integer ≠ 0 := by
    refine left_ne_zero_of_mul (b := R.c₂) ?_
    rw [IntegralCoefficientData.distinguished_integer, ← R.aeval_tower_eq_eval_map]; exact mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc
  have hga := prod_pow_pred_ne_zero hU
  have hgb := prod_pow_pred_ne_zero hV
  have mem_bot_of_is_algebraic := prod_pow_pred_ne_zero hW
  have hφ : log_residue_norm R.distinguished_integer_1 = log_residue_norm (∏ j, R.transform_germ_index j ^ (ex r j - 1)) +
      log_residue_norm (∏ j, R.ub j ^ (ex r j - 1)) + log_residue_norm (∏ j, R.unit_of_sub_mem_nonunits j ^ (ex r j - 1)) := by
    rw [IntegralCoefficientData.distinguished_integer_1, log_residue_norm_mul _ _ (mul_ne_zero hga hgb) mem_bot_of_is_algebraic,
      log_residue_norm_mul _ _ hga hgb]
  have hψ : integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_degree_map = R.distinguished_integer_1 := rfl
  refine ⟨by rw [zc]; exact mul_ne_zero h_loc_18298 R.hc, pow_ne_zero _ hμ, ?_, ?_, ?_⟩
  ·
    have h1 := log_abs_int_le (Algebra.norm ℤ (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.c))
    change log_residue_norm _ ≤ _ at h1
    rw [zc, log_residue_norm_mul _ _ h_loc_18298 R.hc] at h1
    rw [zc]
    have h2 : 3 * (finrank ℚ F : ℝ) + 1 ≤ combined_polynomial_bound_1 (finrank ℚ F) r * w_arith.translated_modular_norm.number_field_log_bound F :=
        by linarith
    linarith [(norm_le_finrank_mul _ h_loc_18298).1, hR.not_countable_image_ball, mul_le_mul_of_nonneg_left h2
      (by positivity : (0 : ℝ) ≤ finrank ℚ F)]
  ·
    have h1 := log_abs_int_le (Algebra.norm ℤ (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_degree_map))
    change log_residue_norm _ ≤ _ at h1
    rw [hψ] at h1 ⊢
    have coordinate_row_pairing := hR.uniform_bound_self_adjoint_integral_matrix.2.2
    have bilinear_mem_shifted_stage := hR.exists_subst_hom_preserving_constant.2.2
    have period_series_value := hR.sc.2.2
    rw [div_eq_mul_inv] at coordinate_row_pairing bilinear_mem_shifted_stage period_series_value ⊢
    generalize (r : ℝ)⁻¹ = t at coordinate_row_pairing bilinear_mem_shifted_stage period_series_value h_mem_2272 h_le_3348 ⊢
    have h_loc_1568 := hR.inv_product_pos_and_le_inv_mul_pow
    have h_loc_4660 := hR.not_countable_image_ball
    have h_loc_9703 := mul_le_mul_of_nonneg_left weight_difference_bound (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have bounded_transcendence_basis_and_generators := mul_le_mul_of_nonneg_left ha₀ (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have representation_bound := mul_le_mul_of_nonneg_left hb₀ (by positivity : (0 : ℝ) ≤ finrank ℚ F)
    have ta := mul_le_mul_of_nonneg_left transform_germ_index h_le_3348
    have tb := mul_le_mul_of_nonneg_left ub h_le_3348
    have scaled_matrix_product_expansion := mul_le_mul_of_nonneg_left unit_of_sub_mem_nonunits h_le_3348
    obtain ⟨ApproximateDerivation, h_le_6141⟩ : ∃ ApproximateDerivation : ℝ, ApproximateDerivation = 2 * K + 2 * r * w_arith.translated_modular_norm.number_field_log_bound F + 10 * finrank ℚ F +
        6 +
        t * (6 * w_arith.translated_modular_norm.number_field_log_bound F + 12 * finrank ℚ F + 6) + 3 * w_arith.translated_modular_norm.number_field_log_bound F := ⟨_, rfl⟩
    have main : (finrank ℚ F : ℝ) * (w_arith.translated_modular_norm.lie_hom_of_commutator (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients) + w_arith.translated_modular_norm.lie_hom_of_commutator
        (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122)) +
        finrank ℚ F * (δ * AbcStatement_1.ht X) - 6 * t * (finrank ℚ F * AbcStatement_1.ht X) -
        finrank ℚ F * ApproximateDerivation ≤ log_residue_norm R.distinguished_integer_1 := by
      rw [h_le_6141]; linarith
    have tX : 0 ≤ (1 - 2 * t) * (6 * w_arith.translated_modular_norm.number_field_log_bound F + 12 * finrank ℚ F + 6) :=
      mul_nonneg (sub_nonneg.2 h_mem_2272) (by positivity)
    have h_loc_13006 : 16 * (finrank ℚ F : ℝ) + 9 ≤ (16 * finrank ℚ F + 9) * w_arith.translated_modular_norm.number_field_log_bound F :=
      le_mul_of_one_le_right (by positivity) hL
    have h_loc_11969 : ApproximateDerivation ≤ combined_polynomial_bound_1 (finrank ℚ F) r * w_arith.translated_modular_norm.number_field_log_bound F := by
      rw [h_le_6141, hK]; linarith
    linarith [mul_le_mul_of_nonneg_left h_loc_11969 (by positivity : (0 : ℝ) ≤ finrank ℚ F)]
  ·
    have h1 : w_arith.derivation_finset_prod (Algebra.norm ℤ (integral_presentation_values R w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_degree_map)) ≤ finrank ℚ F * w_arith.translated_modular_norm.lie_hom_of_commutator
        R.distinguished_integer_1 :=
      norm_height_le _
    have h2 : w_arith.translated_modular_norm.lie_hom_of_commutator R.distinguished_integer_1 ≤ w_arith.translated_modular_norm.lie_hom_of_commutator (∏ j, R.transform_germ_index j ^ (ex r j - 1)) +
        w_arith.translated_modular_norm.lie_hom_of_commutator (∏ j, R.ub j ^ (ex r j - 1)) + w_arith.translated_modular_norm.lie_hom_of_commutator (∏ j, R.unit_of_sub_mem_nonunits j ^ (ex r j - 1)) := by
      rw [IntegralCoefficientData.distinguished_integer_1]
      linarith [modular_size_mul_le ((∏ j, R.transform_germ_index j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)))
        (∏ j, R.unit_of_sub_mem_nonunits j ^ (ex r j - 1)), modular_size_mul_le (∏ j, R.transform_germ_index j ^ (ex r j - 1))
        (∏ j, R.ub j ^ (ex r j - 1))]
    have eventually_eq_chart_transition := hR.uniform_bound_self_adjoint_integral_matrix.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have chart_repr_eventually_eq_comp := hR.exists_subst_hom_preserving_constant.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have scaled_degree_difference_correction := hR.sc.2.1 (fun j => ex r j - 1) fun j => Nat.sub_le _ _
    have Q : w_arith.translated_modular_norm.lie_hom_of_commutator R.distinguished_integer_1 ≤ 10 * AbcStatement_1.ht X := by
      linarith [hR.bounded_aeval_int, hR.map_polynomial_family_comp, hR.eval_eq_zero_of_aeval_eq_zero_of_indep]
    calc _ ≤ finrank ℚ F * w_arith.translated_modular_norm.lie_hom_of_commutator R.distinguished_integer_1 := h1
      _ ≤ finrank ℚ F * (10 * AbcStatement_1.ht X) := by gcongr
      _ = _ := by ring

end ExplicitBounds_1.NumberFieldIdeals_2
