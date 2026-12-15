import P.ShiftedPolynomialRelations_M83255
import P.FgAdjoinAndIsTranscendenceBasis_M11848

noncomputable section
namespace w_arith.F
open NumberField Module w_arith.translated_modular_norm
open Ari_102.Pri_101.PrimeSupport_2 (ex)

namespace IntegerHeightBounds
variable {F : Type} [Field F] [NumberField F]

theorem log_abs_int_le (n : ℤ) : Real.log |(n : ℝ)| ≤ derivation_finset_prod n := by
  rcases eq_or_ne n 0 with rfl | h
  · simp [derivation_finset_prod]
  · exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast h)) (le_max_right _ _)

theorem rational_weight_eq_log_abs (n : ℤ) (h : n ≠ 0) : derivation_finset_prod n = Real.log |(n : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
  unfold derivation_finset_prod; rw [max_eq_right h1]

theorem integer_weight_le_of_log_le (n : ℤ) (h : n ≠ 0) {B : ℝ} (hB : Real.log |(n : ℝ)| ≤ B) : derivation_finset_prod n ≤ B := by
  rw [rational_weight_eq_log_abs n h]; exact hB

theorem integer_power_height_le (x : ℤ) (k : ℕ) : derivation_finset_prod (x ^ k) ≤ k * derivation_finset_prod x := by
  induction k with
  | zero => simp [derivation_finset_prod]
  | succ k ih =>
    rw [pow_succ]
    have := integer_height_mul_le (x ^ k) x
    push_cast
    linarith

theorem derivation_prod_expansion (a b c e f : ℤ) : derivation_finset_prod (a * b * c * e * f) ≤ derivation_finset_prod a + derivation_finset_prod b + derivation_finset_prod c + derivation_finset_prod e + derivation_finset_prod f := by
  have := integer_height_mul_le (a * b * c * e) f
  have := integer_height_mul_le (a * b * c) e
  have := integer_height_mul_le (a * b) c
  have := integer_height_mul_le a b
  linarith

theorem weighted_pair_ne_zero {r : ℕ} {u : Fin (r ^ 2 + 1) → 𝓞 F} (h : ∏ j, u j ^ ex r j ≠ 0) :
    ∏ j, u j ^ (ex r j - 1) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff] at h ⊢
  intro j hj
  have hj' := h j hj
  rcases Nat.eq_zero_or_pos (ex r j) with he | he
  · rw [he]; simp
  · exact pow_ne_zero _ (fun h0 => hj' (by rw [h0]; exact zero_pow he.ne'))

end IntegerHeightBounds

open IntegerHeightBounds in
theorem number_field_polynomial_estimate_18 : number_field_polynomial_condition_225 := by
  intro hL F _ _ r hr δ X R hB hδ hh
  have Lmul : ∀ x y : 𝓞 F, lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y := fun x y => (hL F x y).1
  have h_loc_15126 : ∀ x : 𝓞 F, x ≠ 0 → 0 ≤ log_residue_norm x ∧ log_residue_norm x ≤ finrank ℚ F * lie_hom_of_commutator x :=
    fun x hx => (hL F x x).2.2.2.2.2.1 hx
  have h_loc_18450 : ∀ x y : 𝓞 F, x ≠ 0 → y ≠ 0 → log_residue_norm (x * y) = log_residue_norm x + log_residue_norm y :=
    fun x y => (hL F x y).2.2.2.2.2.2.1
  have Lint : ∀ n : ℤ, lie_hom_of_commutator (n : 𝓞 F) = derivation_finset_prod n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have coefficient_norm_4 : (1 : ℝ) ≤ number_field_log_bound F := one_le_number_field_log_bound_1 F
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have rea_104 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h_loc_10698 : (r : ℝ) ≠ 0 := by positivity
  have trace_bound_of_entry_bounds : (r : ℝ)⁻¹ * r = 1 := inv_mul_cancel₀ h_loc_10698
  have exc_101 : (0 : ℝ) ≤ (r : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have height_pair_one : (r : ℝ)⁻¹ ≤ 1 / 2 := by nlinarith [mul_nonneg exc_101 (sub_nonneg.mpr rea_104)]
  have e2 : (2 : ℝ) / r = 2 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have eval_zero_combination_eq_sq : (6 : ℝ) / r = 6 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have hE : (integral_degree_bound_5 (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    simp only [integral_degree_bound_5]; push_cast; ring
  have hcF : (ideal_complexity_bound (finrank ℚ F) r : ℝ) =
      100 * ((integral_degree_bound_5 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    simp only [ideal_complexity_bound]; push_cast; ring
  have matrix_geometry_eq : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have := pow_nonneg hD.le 2
    have := pow_nonneg hD.le 3
    nlinarith
  have h_loc_664 : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (integral_degree_bound_5 (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have h_loc_20398 : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    have h1 : (1 : ℝ) ≤ r := by linarith
    calc (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (r : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have hlo_118 : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have h_loc_24591 : (integral_degree_bound_5 (finrank ℚ F) : ℝ) ≤ (integral_degree_bound_5 (finrank ℚ F) : ℝ) * number_field_log_bound F :=
    le_mul_of_one_le_right (by positivity) coefficient_norm_4
  have h_loc_13296 : (0 : ℝ) ≤ (finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * number_field_log_bound F) := by positivity
  have h_loc_24296 : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * number_field_log_bound F := le_mul_of_one_le_right hlo_118 coefficient_norm_4
  have h_loc_7313 : (r : ℝ) * finrank ℚ F ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    mul_le_mul_of_nonneg_right h_loc_20398 hD.le
  have h_loc_14323 : (ideal_complexity_bound (finrank ℚ F) r : ℝ) ≤ (ideal_complexity_bound (finrank ℚ F) r : ℝ) * number_field_log_bound F := by
    exact le_mul_of_one_le_right (by positivity) coefficient_norm_4
  have h_loc_2362 : (0 : ℝ) ≤ AbcStatement_1.ht X := le_trans (by positivity) hh

  have h_loc_14352 : (finrank ℚ F : ℝ) ≠ 0 := hD.ne'
  have h_lt_325 : (0 : ℝ) ≤ number_field_log_bound F := by linarith
  have number_field_polynomial_4 : (1 : ℝ) ≤ (integral_degree_bound_5 (finrank ℚ F) : ℝ) := by linarith
  obtain ⟨hna, hnb, hnc, hsa, qua_113, first_period_eq⟩ := R.hn
  have hM1 : R.M₁ ≠ 0 := by
    unfold ShiftedPolynomialRelations.M₁
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hsa) (pow_ne_zero _ qua_113))
      hna) hnb) hnc
  have hμ : R.μ ≠ 0 := mul_ne_zero first_period_eq hM1
  have h_loc_4903 : (R.μ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hμ
  have h_loc_1584 : (R.M₁ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hM1
  have zc : integral_presentation_values R IntegralLieBracketBasis.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
  have finite_type_countable_fibre_relations : integral_presentation_values R IntegralLieBracketBasis.m = (R.μ : 𝓞 F) ^ 2 := rfl
  have h_loc_2196 : integral_presentation_values R IntegralLieBracketBasis.exists_bounded_degree_map = R.φ := rfl
  have norm_sub_real_le_one_add_im : integral_presentation_values R IntegralLieBracketBasis.exists_polynomial_circuit_coefficients = ((R.μ * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
    have complex_linear_part_basis : (R.nonarchimedean_sum_le_one_mul : 𝓞 F) * R.a = R.U * R.a₂ := R.complex_linear_part_basis
    show (R.μ : 𝓞 F) * R.U * R.a₁ = _
    simp only [ShiftedPolynomialRelations.a₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.exists_subst_hom_preserving_constant : 𝓞 F) ^ r * R.nb * R.not_countable_image_ball)) * complex_linear_part_basis
  have analytic_action_of_algebraic_data : integral_presentation_values R IntegralLieBracketBasis.exi_122 =
      ((R.μ * R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
    have antilinear_part_eq : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.antilinear_part_eq
    show (R.μ : 𝓞 F) * R.V * R.b₁ = _
    simp only [ShiftedPolynomialRelations.b₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.uniform_bound_self_adjoint_integral_matrix : 𝓞 F) ^ r * R.nonarchimedean_sum_le_one_mul * R.not_countable_image_ball)) * antilinear_part_eq
  have h_le_3329 : derivation_finset_prod R.M₀ ≤ ((finrank ℚ F : ℝ) + integral_degree_bound_5 (finrank ℚ F)) * number_field_log_bound F :=
    integer_weight_le_of_log_le _ first_period_eq (by have := hB.integer_ring_eq; have := hB.gcd; linarith)
  have h_le_1709 : derivation_finset_prod R.uniform_bound_self_adjoint_integral_matrix ≤ finrank ℚ F * number_field_log_bound F := integer_weight_le_of_log_le _ hsa hB.integer_data_eq.1
  have lsb : derivation_finset_prod R.exists_subst_hom_preserving_constant ≤ finrank ℚ F * number_field_log_bound F := integer_weight_le_of_log_le _ qua_113 hB.integer_ring_data_1.1
  have h_le_305 : derivation_finset_prod R.nonarchimedean_sum_le_one_mul ≤ (r : ℝ) ^ 4 * finrank ℚ F * number_field_log_bound F := integer_weight_le_of_log_le _ hna hB.uniform_bound_self_adjoint_integral_matrix.1
  have h_le_3002 : derivation_finset_prod R.nb ≤ (r : ℝ) ^ 4 * finrank ℚ F * number_field_log_bound F := integer_weight_le_of_log_le _ hnb hB.exists_subst_hom_preserving_constant.1
  have h_le_981 : derivation_finset_prod R.not_countable_image_ball ≤ (r : ℝ) ^ 4 * finrank ℚ F * number_field_log_bound F := integer_weight_le_of_log_le _ hnc hB.sc.1
  have h_le_3837 : derivation_finset_prod R.M₁ ≤ derivation_finset_prod (R.uniform_bound_self_adjoint_integral_matrix ^ r) + derivation_finset_prod (R.exists_subst_hom_preserving_constant ^ r) + derivation_finset_prod R.nonarchimedean_sum_le_one_mul + derivation_finset_prod R.nb + derivation_finset_prod R.not_countable_image_ball :=
    derivation_prod_expansion _ _ _ _ _
  have h_le_2220 : derivation_finset_prod R.μ ≤ derivation_finset_prod R.M₀ + derivation_finset_prod R.M₁ := integer_height_mul_le _ _
  have h_loc_15368 := integer_power_height_le R.uniform_bound_self_adjoint_integral_matrix r
  have h_loc_7021 := integer_power_height_le R.exists_subst_hom_preserving_constant r
  have derivation_residue_add : (r : ℝ) * derivation_finset_prod R.uniform_bound_self_adjoint_integral_matrix ≤ r * (finrank ℚ F * number_field_log_bound F) := mul_le_mul_of_nonneg_left h_le_1709 (by positivity)
  have h_loc_8118 : (r : ℝ) * derivation_finset_prod R.exists_subst_hom_preserving_constant ≤ r * (finrank ℚ F * number_field_log_bound F) := mul_le_mul_of_nonneg_left lsb (by positivity)
  have lia : derivation_finset_prod (R.μ * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball) ≤
      derivation_finset_prod R.μ + derivation_finset_prod (R.exists_subst_hom_preserving_constant ^ r) + derivation_finset_prod R.nonarchimedean_sum_le_one_mul + derivation_finset_prod R.nb + derivation_finset_prod R.not_countable_image_ball := derivation_prod_expansion _ _ _ _ _
  have lib : derivation_finset_prod (R.μ * R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball) ≤
      derivation_finset_prod R.μ + derivation_finset_prod (R.uniform_bound_self_adjoint_integral_matrix ^ r) + derivation_finset_prod R.nonarchimedean_sum_le_one_mul + derivation_finset_prod R.nb + derivation_finset_prod R.not_countable_image_ball := derivation_prod_expansion _ _ _ _ _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((finrank ℚ F : ℝ) + integral_degree_bound_5 (finrank ℚ F)) * number_field_log_bound F +
      3 * r * finrank ℚ F * number_field_log_bound F + 6 * (r : ℝ) ^ 4 * finrank ℚ F * number_field_log_bound F := ⟨_, rfl⟩
  have h_le_3090 : derivation_finset_prod (R.μ * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball) ≤ K := by rw [hK]; linarith
  have h_le_4775 : derivation_finset_prod (R.μ * R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball) ≤ K := by rw [hK]; linarith
  have ha0 : lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.exists_polynomial_circuit_coefficients) ≤ derivation_finset_prod (R.μ * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball) + lie_hom_of_commutator (R.a * R.ζ ^ r) := by
    have := Lmul ((R.μ * R.exists_subst_hom_preserving_constant ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [Lint] at this; rw [norm_sub_real_le_one_add_im]; exact this
  have analytic_polynomial_condition_of_special_linear : lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.exi_122) ≤
      derivation_finset_prod (R.μ * R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball) + lie_hom_of_commutator ((R.c - R.a) * R.ξ ^ r) := by
    have := Lmul ((R.μ * R.uniform_bound_self_adjoint_integral_matrix ^ r * R.nonarchimedean_sum_le_one_mul * R.nb * R.not_countable_image_ball : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [Lint] at this; rw [analytic_action_of_algebraic_data]; exact this
  have n746359 : (finrank ℚ F : ℝ) * lie_hom_of_commutator (R.a * R.ζ ^ r) ≤ log_residue_norm R.a + finrank ℚ F * (r * number_field_log_bound F) := by
    have := mul_le_mul_of_nonneg_left hB.integer_data_eq.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (log_residue_norm R.a / finrank ℚ F) = log_residue_norm R.a := by field_simp
    rw [mul_add, e] at this; exact this
  have power_bounds_of_rank_le : (finrank ℚ F : ℝ) * lie_hom_of_commutator ((R.c - R.a) * R.ξ ^ r) ≤
      log_residue_norm (R.c - R.a) + finrank ℚ F * (r * number_field_log_bound F) := by
    have := mul_le_mul_of_nonneg_left hB.integer_ring_data_1.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (log_residue_norm (R.c - R.a) / finrank ℚ F) = log_residue_norm (R.c - R.a) := by field_simp
    rw [mul_add, e] at this; exact this
  have h_loc_2446 := mul_le_mul_of_nonneg_left ha0 hD.le
  have h_loc_5343 := mul_le_mul_of_nonneg_left analytic_polynomial_condition_of_special_linear hD.le
  have h_loc_10019 := mul_le_mul_of_nonneg_left h_le_3090 hD.le
  have h_loc_1947 := mul_le_mul_of_nonneg_left h_le_4775 hD.le
  have commutator_eq_generator := h_loc_15126 R.a hB.ha
  have ScaleDominates := h_loc_15126 (R.c - R.a) hB.hb
  have UnitRatioConditions := h_loc_15126 R.c R.hc
  have transform_germ_index : log_residue_norm R.a ≤ finrank ℚ F * (AbcStatement_1.ht X + number_field_log_bound F + (3 * finrank ℚ F + 1)) := by
    have := mul_le_mul_of_nonneg_left hB.bounded_aeval_int hD.le; linarith [commutator_eq_generator.2]
  have ub : log_residue_norm (R.c - R.a) ≤ finrank ℚ F * (AbcStatement_1.ht X + number_field_log_bound F + (3 * finrank ℚ F + 1) + 1) := by
    have := mul_le_mul_of_nonneg_left hB.map_polynomial_family_comp hD.le; linarith [ScaleDominates.2]
  have unit_of_sub_mem_nonunits : log_residue_norm R.c ≤ finrank ℚ F * (AbcStatement_1.ht X + number_field_log_bound F) := by
    have := mul_le_mul_of_nonneg_left hB.eval_eq_zero_of_aeval_eq_zero_of_indep hD.le; linarith [UnitRatioConditions.2]
  have ta := mul_le_mul_of_nonneg_left transform_germ_index exc_101
  have tb := mul_le_mul_of_nonneg_left ub exc_101
  have scaled_matrix_product_expansion := mul_le_mul_of_nonneg_left unit_of_sub_mem_nonunits exc_101
  have hU : (∏ j, R.transform_germ_index j ^ ex r j) ≠ 0 := by
    intro h0
    have complex_linear_part_basis : (R.nonarchimedean_sum_le_one_mul : 𝓞 F) * R.a = (∏ j, R.transform_germ_index j ^ ex r j) * R.a₂ := R.complex_linear_part_basis
    rw [h0, zero_mul] at complex_linear_part_basis
    exact mul_ne_zero (Int.cast_ne_zero.mpr hna) hB.ha complex_linear_part_basis
  have hV : (∏ j, R.ub j ^ ex r j) ≠ 0 := by
    intro h0
    have antilinear_part_eq : (R.nb : 𝓞 F) * (R.c - R.a) = (∏ j, R.ub j ^ ex r j) * R.b₂ := R.antilinear_part_eq
    rw [h0, zero_mul] at antilinear_part_eq
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnb) hB.hb antilinear_part_eq
  have hW : (∏ j, R.unit_of_sub_mem_nonunits j ^ ex r j) ≠ 0 := by
    intro h0
    have aeval_tower_eq_eval_map : (R.not_countable_image_ball : 𝓞 F) * R.c = (∏ j, R.unit_of_sub_mem_nonunits j ^ ex r j) * R.c₂ := R.aeval_tower_eq_eval_map
    rw [h0, zero_mul] at aeval_tower_eq_eval_map
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc aeval_tower_eq_eval_map
  have hga := weighted_pair_ne_zero hU
  have hgb := weighted_pair_ne_zero hV
  have mem_bot_of_is_algebraic := weighted_pair_ne_zero hW
  have h_loc_9354 : log_residue_norm R.φ = log_residue_norm (∏ j, R.transform_germ_index j ^ (ex r j - 1)) + log_residue_norm (∏ j, R.ub j ^ (ex r j - 1)) +
      log_residue_norm (∏ j, R.unit_of_sub_mem_nonunits j ^ (ex r j - 1)) := by
    show log_residue_norm ((∏ j, R.transform_germ_index j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) *
      (∏ j, R.unit_of_sub_mem_nonunits j ^ (ex r j - 1))) = _
    rw [h_loc_18450 _ _ (mul_ne_zero hga hgb) mem_bot_of_is_algebraic, h_loc_18450 _ _ hga hgb]
  have coordinate_row_pairing := hB.uniform_bound_self_adjoint_integral_matrix.2.2
  have bilinear_mem_shifted_stage := hB.exists_subst_hom_preserving_constant.2.2
  have period_series_value := hB.sc.2.2
  rw [e2] at coordinate_row_pairing bilinear_mem_shifted_stage period_series_value
  have inv_product_pos_and_le_inv_mul_pow := hB.inv_product_pos_and_le_inv_mul_pow
  have not_countable_image_ball := hB.not_countable_image_ball
  have h_le_2837 := mul_le_mul_of_nonneg_left hδ hD.le
  obtain ⟨ApproximateDerivation, h_le_6141⟩ : ∃ ApproximateDerivation : ℝ, ApproximateDerivation = 2 * K + 2 * r * number_field_log_bound F + 10 * finrank ℚ F + 6 +
      (r : ℝ)⁻¹ * (6 * number_field_log_bound F + 12 * finrank ℚ F + 6) + 3 * number_field_log_bound F := ⟨_, rfl⟩
  have main : (finrank ℚ F : ℝ) * (lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.exists_polynomial_circuit_coefficients) + lie_hom_of_commutator (integral_presentation_values R IntegralLieBracketBasis.exi_122)) +
      finrank ℚ F * (δ * AbcStatement_1.ht X) - 6 * (r : ℝ)⁻¹ * (finrank ℚ F * AbcStatement_1.ht X) -
      finrank ℚ F * ApproximateDerivation ≤ log_residue_norm R.φ := by
    rw [h_le_6141]; linarith
  have tX : (r : ℝ)⁻¹ * (6 * number_field_log_bound F + 12 * finrank ℚ F + 6) ≤ 1 / 2 * (6 * number_field_log_bound F + 12 * finrank ℚ F + 6) :=
    mul_le_mul_of_nonneg_right height_pair_one (by positivity)
  have h_loc_13006 : 16 * (finrank ℚ F : ℝ) + 9 ≤ (16 * finrank ℚ F + 9) * number_field_log_bound F :=
    le_mul_of_one_le_right (by positivity) coefficient_norm_4
  have h_loc_21330 : (0 : ℝ) ≤ (r : ℝ) ^ 4 * finrank ℚ F := by positivity
  have PeriodGrowthBounds : 2 * (integral_degree_bound_5 (finrank ℚ F) : ℝ) + 18 * finrank ℚ F + 6 * r * finrank ℚ F +
      12 * (r : ℝ) ^ 4 * finrank ℚ F + 2 * r + 15 ≤ ideal_complexity_bound (finrank ℚ F) r := by
    rw [hcF]; linarith
  have h_loc_16097 := mul_le_mul_of_nonneg_right PeriodGrowthBounds h_lt_325
  have h_le_1676 : ApproximateDerivation ≤ (ideal_complexity_bound (finrank ℚ F) r : ℝ) * number_field_log_bound F := by
    rw [h_le_6141, hK]; linarith
  have h_loc_9941 := mul_le_mul_of_nonneg_left h_le_1676 hD.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [zc]; exact mul_ne_zero (mul_ne_zero h_loc_4903 h_loc_1584) R.hc
  · rw [finite_type_countable_fibre_relations]; exact pow_ne_zero _ h_loc_4903
  ·
    have h1 : log_residue_norm (integral_presentation_values R IntegralLieBracketBasis.c) ≤ derivation_finset_prod (Algebra.norm ℤ (integral_presentation_values R IntegralLieBracketBasis.c)) := log_abs_int_le _
    rw [zc, h_loc_18450 _ _ (mul_ne_zero h_loc_4903 h_loc_1584) R.hc] at h1
    have h2 := (h_loc_15126 _ (mul_ne_zero h_loc_4903 h_loc_1584)).1
    have h3 : 3 * (finrank ℚ F : ℝ) + 1 ≤ (ideal_complexity_bound (finrank ℚ F) r : ℝ) * number_field_log_bound F := by
      have : 3 * (finrank ℚ F : ℝ) + 1 ≤ (ideal_complexity_bound (finrank ℚ F) r : ℝ) := by
        rw [hcF]; linarith
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hD.le
    rw [zc]; linarith
  ·
    have h1 : log_residue_norm R.φ ≤ derivation_finset_prod (Algebra.norm ℤ (integral_presentation_values R IntegralLieBracketBasis.exists_bounded_degree_map)) := by rw [h_loc_2196]; exact log_abs_int_le _
    rw [eval_zero_combination_eq_sq]; linarith
  ·
    have h1 : derivation_finset_prod (Algebra.norm ℤ (integral_presentation_values R IntegralLieBracketBasis.exists_bounded_degree_map)) ≤ finrank ℚ F * lie_hom_of_commutator R.φ := by
      rw [h_loc_2196]; exact norm_height_le_finrank_mul _
    have h2 : lie_hom_of_commutator R.φ ≤ lie_hom_of_commutator (∏ j, R.transform_germ_index j ^ (ex r j - 1)) + lie_hom_of_commutator (∏ j, R.ub j ^ (ex r j - 1)) +
        lie_hom_of_commutator (∏ j, R.unit_of_sub_mem_nonunits j ^ (ex r j - 1)) := by
      have := Lmul ((∏ j, R.transform_germ_index j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)))
        (∏ j, R.unit_of_sub_mem_nonunits j ^ (ex r j - 1))
      have := Lmul (∏ j, R.transform_germ_index j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
      show lie_hom_of_commutator ((∏ j, R.transform_germ_index j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) *
        (∏ j, R.unit_of_sub_mem_nonunits j ^ (ex r j - 1))) ≤ _
      linarith
    have eventually_eq_chart_transition : lie_hom_of_commutator (∏ j, R.transform_germ_index j ^ (ex r j - 1)) ≤ lie_hom_of_commutator R.a + (r : ℝ) ^ 4 * number_field_log_bound F :=
      hB.uniform_bound_self_adjoint_integral_matrix.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have chart_repr_eventually_eq_comp : lie_hom_of_commutator (∏ j, R.ub j ^ (ex r j - 1)) ≤ lie_hom_of_commutator (R.c - R.a) + (r : ℝ) ^ 4 * number_field_log_bound F :=
      hB.exists_subst_hom_preserving_constant.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have scaled_degree_difference_correction : lie_hom_of_commutator (∏ j, R.unit_of_sub_mem_nonunits j ^ (ex r j - 1)) ≤ lie_hom_of_commutator R.c + (r : ℝ) ^ 4 * number_field_log_bound F :=
      hB.sc.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have h_loc_15149 : (ideal_complexity_bound (finrank ℚ F) r : ℝ) * number_field_log_bound F =
        100 * ((integral_degree_bound_5 (finrank ℚ F) : ℝ) * number_field_log_bound F) + 100 * ((finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * number_field_log_bound F)) +
        100 * ((r : ℝ) ^ 4 * number_field_log_bound F) := by rw [hcF]; ring
    have hLE : number_field_log_bound F ≤ (integral_degree_bound_5 (finrank ℚ F) : ℝ) * number_field_log_bound F := le_mul_of_one_le_left h_lt_325 number_field_polynomial_4
    have Q : lie_hom_of_commutator (∏ j, R.transform_germ_index j ^ (ex r j - 1)) + lie_hom_of_commutator (∏ j, R.ub j ^ (ex r j - 1)) +
        lie_hom_of_commutator (∏ j, R.unit_of_sub_mem_nonunits j ^ (ex r j - 1)) ≤ 10 * AbcStatement_1.ht X := by
      have := hB.bounded_aeval_int; have := hB.map_polynomial_family_comp; have := hB.eval_eq_zero_of_aeval_eq_zero_of_indep
      linarith
    have h3 := mul_le_mul_of_nonneg_left (h2.trans Q) hD.le
    linarith

end w_arith.F
