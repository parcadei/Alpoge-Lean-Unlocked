module

public import Mathlib

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.RealBlockBounds

def exists_integral_commutator_expansion (k σ hi M T ϖ s : ℝ) : ℝ := k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T

structure Std (k σ lo hi M Θ T ϖ s Φ K : ℝ) : Prop where
  one_le_k : 1 ≤ k
  one_le_sigma : 1 ≤ σ
  sigma_le : σ ≤ s
  one_le_cast_add_one : 1 ≤ M
  two_le_theta : 2 ≤ Θ
  hundred_le_thirtieth_power : 100 ≤ T
  theta_sq_le_phi : Θ ^ 2 ≤ Φ
  lo_pos_and_le : 0 < lo
  lo_le_specialization : lo ≤ hi
  exp_factor_le_scale_sq : 4 * hi ≤ k * σ
  varpi_nonneg : 0 ≤ ϖ
  one_le_parameter_1 : 100 ≤ K

variable {k σ lo hi M Θ T ϖ s Φ K : ℝ}

theorem Std.valuation_monomial_lt_comparison (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    0 ≤ k * hi * σ * ϖ ∧ 0 ≤ hi ^ 2 ∧ 0 ≤ M * k ^ 2 * s ∧ 0 ≤ k ^ 2 * σ ^ 2 / T := by
  have hk : 0 ≤ k := by linarith [h.one_le_k]
  have hσ : 0 ≤ σ := by linarith [h.one_le_sigma]
  have hhi : 0 ≤ hi := by linarith [h.lo_pos_and_le, h.lo_le_specialization]
  have hM : 0 ≤ M := by linarith [h.one_le_cast_add_one]
  have hs : 0 ≤ s := by linarith [h.one_le_sigma, h.sigma_le]
  have hT : 0 ≤ T := by linarith [h.hundred_le_thirtieth_power]
  exact ⟨mul_nonneg (mul_nonneg (mul_nonneg hk hhi) hσ) h.varpi_nonneg, sq_nonneg hi,
    mul_nonneg (mul_nonneg hM (sq_nonneg k)) hs, div_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg σ)) hT⟩

theorem commutator_expansion_nonneg (h : Std k σ lo hi M Θ T ϖ s Φ K) : 0 ≤ exists_integral_commutator_expansion k σ hi M T ϖ s := by
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := h.valuation_monomial_lt_comparison
  unfold exists_integral_commutator_expansion
  linarith

theorem Std.commutator_expansion_lower_bounds (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    k * hi * σ * ϖ ≤ exists_integral_commutator_expansion k σ hi M T ϖ s ∧ hi ^ 2 ≤ exists_integral_commutator_expansion k σ hi M T ϖ s ∧ M * k ^ 2 * s ≤ exists_integral_commutator_expansion k σ hi M T ϖ s ∧
      k ^ 2 * σ ^ 2 / T ≤ exists_integral_commutator_expansion k σ hi M T ϖ s := by
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := h.valuation_monomial_lt_comparison
  unfold exists_integral_commutator_expansion
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Std.configuration_map_normalization (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    0 < k ∧ 0 < σ ∧ 0 < hi ∧ 1 ≤ M ∧ 0 < T⁻¹ ∧ T⁻¹ ≤ 1 ∧ 4 ≤ Φ ∧ Θ ≤ Φ ∧ 4 ≤ Φ * M ∧ 1 ≤ s ∧
      hi ≤ k * σ ∧ 1 ≤ M * k ^ 2 * s ∧ 0 ≤ Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s := by
  have hk := h.one_le_k
  have hσ := h.one_le_sigma
  have hM := h.one_le_cast_add_one
  have hΘ := h.two_le_theta
  have h_loc_4922 := h.theta_sq_le_phi
  have hhi : 0 < hi := lt_of_lt_of_le h.lo_pos_and_le h.lo_le_specialization
  have hs : 1 ≤ s := le_trans hσ h.sigma_le
  have valuation_condition_of_analytic_hypotheses : 1 ≤ k ^ 2 := one_le_pow₀ hk
  have hT : 1 ≤ T := by linarith [h.hundred_le_thirtieth_power]
  have h_le_1909 : 4 ≤ Φ := by nlinarith
  have h_le_2486 : 4 ≤ Φ * M := by nlinarith
  refine ⟨by linarith, by linarith, hhi, hM, inv_pos.2 (by linarith), inv_le_one_of_one_le₀ hT, h_le_1909,
    by nlinarith, h_le_2486, hs, by linarith [h.exp_factor_le_scale_sq], ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM valuation_condition_of_analytic_hypotheses) hs
  · exact mul_nonneg (by linarith) (commutator_expansion_nonneg h)

theorem Std.le_scaled_commutator_expansion (h : Std k σ lo hi M Θ T ϖ s Φ K) {x : ℝ} (hx : x ≤ exists_integral_commutator_expansion k σ hi M T ϖ s) :
    x ≤ Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s := by
  obtain ⟨-, -, -, -, -, -, -, -, h_le_2486, -, -, -, -⟩ := h.configuration_map_normalization
  exact hx.trans (le_mul_of_one_le_left (commutator_expansion_nonneg h) (by linarith))

theorem Std.commutator_product_bound (h : Std k σ lo hi M Θ T ϖ s Φ K) {c : ℝ} (hc : c ≤ K) :
    c * (Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s) ≤ K * Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h_loc_24806⟩ := h.configuration_map_normalization
  have := mul_le_mul_of_nonneg_right hc h_loc_24806
  linarith

theorem Std.standard_parameter_product_le (h : Std k σ lo hi M Θ T ϖ s Φ K) {θ : ℝ} (hθ : θ ≤ Φ) :
    θ * (M * k ^ 2 * σ) ≤ Φ * M * (M * k ^ 2 * s) := by
  obtain ⟨hk, hσ, -, hM, -, -, h_le_1909, h_loc_4922, -, -, -, -, -⟩ := h.configuration_map_normalization
  have h1 : M * k ^ 2 * σ ≤ M * k ^ 2 * s :=
    mul_le_mul_of_nonneg_left h.sigma_le (mul_nonneg (by linarith) (sq_nonneg k))
  have h2 : M * k ^ 2 * s ≤ M * (M * k ^ 2 * s) :=
    le_mul_of_one_le_left (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg k)) (by linarith [h.sigma_le])) hM
  have h3 : 0 ≤ M * k ^ 2 * σ := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg k)) hσ.le
  have := mul_le_mul hθ (h1.trans h2) h3 (by linarith)
  linarith

theorem Std.scaled_commutator_bound (h : Std k σ lo hi M Θ T ϖ s Φ K) {θ x : ℝ} (hθ : θ ≤ Φ) (hx0 : 0 ≤ x)
    (hx : x ≤ exists_integral_commutator_expansion k σ hi M T ϖ s) : θ * M * x ≤ Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s := by
  obtain ⟨-, -, -, hM, -, -, h_le_1909, -, -, -, -, -, -⟩ := h.configuration_map_normalization
  exact mul_le_mul (mul_le_mul_of_nonneg_right hθ (by linarith)) hx hx0 (by nlinarith)

theorem Std.scaled_square_bounds (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    k * (k * σ) * (σ / T ^ 2) ≤ k ^ 2 * σ ^ 2 / T ∧ 0 ≤ k * (k * σ) * (σ / T ^ 2) := by
  obtain ⟨hk, hσ, -, -, exc_101, mem_base_of_mem_dvr_localizations, -, -, -, -, -, -, -⟩ := h.configuration_map_normalization
  obtain ⟨-, -, -, integral_base_of_positive_level⟩ := h.valuation_monomial_lt_comparison
  have adj_101 : 0 < T := by linarith [h.hundred_le_thirtieth_power]
  have e : k * (k * σ) * (σ / T ^ 2) = k ^ 2 * σ ^ 2 / T * T⁻¹ := by field_simp
  refine ⟨?_, ?_⟩
  · rw [e]
    calc k ^ 2 * σ ^ 2 / T * T⁻¹ ≤ k ^ 2 * σ ^ 2 / T * 1 := mul_le_mul_of_nonneg_left mem_base_of_mem_dvr_localizations integral_base_of_positive_level
      _ = _ := mul_one _
  · rw [e]
    exact mul_nonneg integral_base_of_positive_level exc_101.le

theorem scaled_square_error_le (h : Std k σ lo hi M Θ T ϖ s Φ K) {S quadratic_terms_le_exp_bound nz : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ M * Θ) (h_arg_2506 : 0 ≤ quadratic_terms_le_exp_bound)
    (twice_const_le : quadratic_terms_le_exp_bound ^ 2 ≤ S + T⁻¹) (h_loc_23329 : 0 ≤ nz) (hnz : nz ≤ σ * quadratic_terms_le_exp_bound + (2 + σ / T ^ 2)) :
    k ^ 2 * nz ^ 2 ≤ k ^ 2 * (σ ^ 2 * S) + K * Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, -, hM, exc_101, mem_base_of_mem_dvr_localizations, h_le_1909, h_loc_4922, h_le_2486, hs1, -, h_arg_13119, h_loc_24806⟩ := h.configuration_map_normalization
  obtain ⟨-, -, def_100, par_102⟩ := h.commutator_expansion_lower_bounds
  obtain ⟨-, -, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := h.valuation_monomial_lt_comparison
  have pol_110 : 1 ≤ T := by linarith [h.hundred_le_thirtieth_power]
  have adj_101 : 0 < T := by linarith
  have hΘ := h.two_le_theta
  have h_loc_20499 : 2 ≤ M * Θ := by nlinarith
  have hu0 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  have h_loc_21716 : σ / T ^ 2 ≤ σ := div_le_self hσ.le (one_le_pow₀ pol_110)
  have h_le_2754 : quadratic_terms_le_exp_bound ≤ M * Θ := by nlinarith [sq_nonneg (quadratic_terms_le_exp_bound - 1)]
  have valuation_condition_of_analytic_hypotheses : 0 ≤ k ^ 2 := sq_nonneg k
  have map_zeta_ratio_inv_action : nz ^ 2 ≤ (σ * quadratic_terms_le_exp_bound + (2 + σ / T ^ 2)) ^ 2 := pow_le_pow_left₀ h_loc_23329 hnz 2
  have determinant_product_equations_of_fintype := mul_le_mul_of_nonneg_left map_zeta_ratio_inv_action valuation_condition_of_analytic_hypotheses
  have unit_equation_ratio_height_le : k ^ 2 * σ ^ 2 * quadratic_terms_le_exp_bound ^ 2 ≤ k ^ 2 * σ ^ 2 * (S + T⁻¹) :=
    mul_le_mul_of_nonneg_left twice_const_le (mul_nonneg valuation_condition_of_analytic_hypotheses (sq_nonneg σ))
  have h_le_4863 : k ^ 2 * σ ^ 2 * T⁻¹ ≤ exists_integral_commutator_expansion k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact par_102
  have f1 : k ^ 2 * σ * quadratic_terms_le_exp_bound ≤ k ^ 2 * σ * (M * Θ) := mul_le_mul_of_nonneg_left h_le_2754 (mul_nonneg valuation_condition_of_analytic_hypotheses hσ.le)
  have h_le_5460 := h.standard_parameter_product_le h_loc_4922
  have h_le_7252 : Φ * M * (M * k ^ 2 * s) ≤ Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s := mul_le_mul_of_nonneg_left def_100 (by nlinarith)
  have f2 : k ^ 2 * σ * quadratic_terms_le_exp_bound * (σ / T ^ 2) ≤ k ^ 2 * σ * (M * Θ) * (σ / T ^ 2) := mul_le_mul_of_nonneg_right f1 hu0
  obtain ⟨x1, x0⟩ := h.scaled_square_bounds
  have h_le_1653 := h.scaled_commutator_bound h_loc_4922 x0 (x1.trans par_102)
  have map_ring_bifiltration_exp_mul_exp : k ^ 2 ≤ M * k ^ 2 * s := by
    have a1 : k ^ 2 ≤ M * k ^ 2 := le_mul_of_one_le_left valuation_condition_of_analytic_hypotheses hM
    have a2 : M * k ^ 2 ≤ M * k ^ 2 * s := le_mul_of_one_le_right (by nlinarith) hs1
    linarith
  have lie_bracket_matrix_intertwine : k ^ 2 * (σ / T ^ 2) ≤ M * k ^ 2 * s := by
    have a1 : k ^ 2 * (σ / T ^ 2) ≤ k ^ 2 * σ := mul_le_mul_of_nonneg_left h_loc_21716 valuation_condition_of_analytic_hypotheses
    have a2 : k ^ 2 * σ ≤ k ^ 2 * s := mul_le_mul_of_nonneg_left h.sigma_le valuation_condition_of_analytic_hypotheses
    have a3 : k ^ 2 * s ≤ M * (k ^ 2 * s) := le_mul_of_one_le_left (by nlinarith) hM
    linarith
  have bracket_eq_zero_of_fixed : k ^ 2 * (σ / T ^ 2) ^ 2 ≤ k ^ 2 * σ ^ 2 / T := by
    have e : k ^ 2 * (σ / T ^ 2) ^ 2 = k ^ 2 * σ ^ 2 / T * (T ^ 3)⁻¹ := by field_simp <;> ring
    rw [e]
    calc k ^ 2 * σ ^ 2 / T * (T ^ 3)⁻¹ ≤ k ^ 2 * σ ^ 2 / T * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)) integral_base_of_positive_level
      _ = _ := mul_one _
  have lift_compatibility_of_intertwining := h.le_scaled_commutator_expansion (map_ring_bifiltration_exp_mul_exp.trans def_100)
  have level_subgroup_of_matrix_and_polynomial := h.le_scaled_commutator_expansion (lie_bracket_matrix_intertwine.trans def_100)
  have polynomial_bound_of_joint_filtration := h.le_scaled_commutator_expansion (bracket_eq_zero_of_fixed.trans par_102)
  have determinant_bounds_of_local_subgroups := h.le_scaled_commutator_expansion h_le_4863
  have preserves_sum_symplectic_forms := h.commutator_product_bound (c := 16) (by linarith [h.one_le_parameter_1])
  have ex : k ^ 2 * (σ * quadratic_terms_le_exp_bound + (2 + σ / T ^ 2)) ^ 2 = k ^ 2 * σ ^ 2 * quadratic_terms_le_exp_bound ^ 2 + 4 * (k ^ 2 * σ * quadratic_terms_le_exp_bound) +
      2 * (k ^ 2 * σ * quadratic_terms_le_exp_bound * (σ / T ^ 2)) + 4 * k ^ 2 + 4 * (k ^ 2 * (σ / T ^ 2)) + k ^ 2 * (σ / T ^ 2) ^ 2 := by ring
  rw [ex] at determinant_product_equations_of_fintype
  linarith

theorem quadratic_remainder_le (h : Std k σ lo hi M Θ T ϖ s Φ K) {S Dg F h_arg_10350 : ℝ} (h_loc_9685 : 0 ≤ h_arg_10350) (h_mem_228 : h_arg_10350 ≤ Φ)
    (hF : F ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + h_arg_10350 * M * (hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T)) :
    F ≤ k ^ 2 * (σ ^ 2 * S) - 2 * k * (σ * Dg) + K * Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s := by
  obtain ⟨-, -, -, hM, -, -, h_le_1909, -, -, -, -, -, -⟩ := h.configuration_map_normalization
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := h.valuation_monomial_lt_comparison
  have combine_arithmetic_bounds : hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T ≤ exists_integral_commutator_expansion k σ hi M T ϖ s := by unfold exists_integral_commutator_expansion; linarith
  have h2 := h.scaled_commutator_bound h_mem_228 (by linarith) combine_arithmetic_bounds
  have h3 := h.commutator_product_bound (c := 1) (by linarith [h.one_le_parameter_1])
  linarith

theorem quadratic_constraint_bound (h : Std k σ lo hi M Θ T ϖ s Φ K) (total_degree_X_and_coeff_le_one : ℝ) (h_subset_83 : 0 ≤ total_degree_X_and_coeff_le_one) (hK : 16 * total_degree_X_and_coeff_le_one + 3 ≤ K)
    {S quadratic_terms_le_exp_bound exists_extension_matrix_data h_arg_13799 local_exponent_sum_sub_correction : ℝ} (twice_const_le : quadratic_terms_le_exp_bound ^ 2 ≤ S + T⁻¹) (exists_bounded_lattice_generators_1 : 2 * (k * σ) * h_arg_13799 - (k * σ) ^ 2 * quadratic_terms_le_exp_bound ^ 2 ≤ exists_extension_matrix_data ^ 2)
    (hip : k * σ * S + local_exponent_sum_sub_correction - (total_degree_X_and_coeff_le_one * Θ ^ 2 * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * √M) + k * σ * T⁻¹) ≤ h_arg_13799) :
    k ^ 2 * (σ ^ 2 * S) + 2 * k * σ * local_exponent_sum_sub_correction - K * Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s ≤ exists_extension_matrix_data ^ 2 := by
  obtain ⟨hk, hσ, hhi, hM, exc_101, mem_base_of_mem_dvr_localizations, h_le_1909, h_loc_4922, h_le_2486, hs1, h_arg_3755, h_arg_13119, h_loc_24806⟩ := h.configuration_map_normalization
  obtain ⟨evr_100, -, def_100, par_102⟩ := h.commutator_expansion_lower_bounds
  obtain ⟨t1, -, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := h.valuation_monomial_lt_comparison
  have val_151 := h.one_le_k
  have h_loc_7430 : 0 ≤ k * σ := mul_nonneg hk.le hσ.le
  have h_le_1350 : Θ ^ 2 ≤ Φ := h.theta_sq_le_phi
  have h_le_4914 : 0 ≤ Φ * M := by linarith
  obtain ⟨x1, x0⟩ := h.scaled_square_bounds
  have h_loc_19033 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  obtain ⟨u, hu⟩ : ∃ u, u = σ / T ^ 2 := ⟨_, rfl⟩
  rw [← hu] at hip x0 x1 h_loc_19033
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (k + 1) * (2 + u) * √M := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = total_degree_X_and_coeff_le_one * Θ ^ 2 * (M * (hi * ϖ + k) + Q) + k * σ * T⁻¹ := ⟨_, rfl⟩
  rw [← hQ, ← hE] at hip
  have hc0 : 0 ≤ 2 + u := by linarith
  have hsq : √M ≤ M := by nlinarith [Real.sq_sqrt (show 0 ≤ M by linarith), Real.sqrt_nonneg M]
  have bracket_quadratic_form_le : Q ≤ 2 * k * (2 + u) * M := by
    rw [hQ]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hc0) hsq (Real.sqrt_nonneg _)
      (mul_nonneg (by linarith) hc0)
  have h_loc_13345 : 0 ≤ total_degree_X_and_coeff_le_one * Θ ^ 2 := mul_nonneg h_subset_83 (sq_nonneg Θ)
  have definable_formula_exists_arrays : 2 * (k * σ) * (total_degree_X_and_coeff_le_one * Θ ^ 2 * Q) ≤ 2 * (k * σ) * (total_degree_X_and_coeff_le_one * Θ ^ 2 * (2 * k * (2 + u) * M)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bracket_quadratic_form_le h_loc_13345) (by linarith)
  have eighth_power_derivation_relation : 2 * (k * σ) * E + (k * σ) ^ 2 * T⁻¹ = 2 * total_degree_X_and_coeff_le_one * (Θ ^ 2 * M * (k * hi * σ * ϖ)) +
      2 * total_degree_X_and_coeff_le_one * (Θ ^ 2 * (M * k ^ 2 * σ)) + 2 * (k * σ) * (total_degree_X_and_coeff_le_one * Θ ^ 2 * Q) + 3 * (k ^ 2 * σ ^ 2 * T⁻¹) := by
    rw [hE]; ring
  have eighth_power_derivation_identity : 2 * (k * σ) * (total_degree_X_and_coeff_le_one * Θ ^ 2 * (2 * k * (2 + u) * M)) =
      8 * total_degree_X_and_coeff_le_one * (Θ ^ 2 * (M * k ^ 2 * σ)) + 4 * total_degree_X_and_coeff_le_one * (Θ ^ 2 * M * (k * (k * σ) * u)) := by ring
  have h_le_4863 : k ^ 2 * σ ^ 2 * T⁻¹ ≤ exists_integral_commutator_expansion k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact par_102
  have a1 := mul_le_mul_of_nonneg_left (h.scaled_commutator_bound h_le_1350 t1 evr_100) h_subset_83
  have a2 := mul_le_mul_of_nonneg_left
    ((h.standard_parameter_product_le h_le_1350).trans (mul_le_mul_of_nonneg_left def_100 h_le_4914)) h_subset_83
  have a3 := mul_le_mul_of_nonneg_left (h.scaled_commutator_bound h_le_1350 x0 (x1.trans par_102)) h_subset_83
  have iterate_two_pow_le_ack := h.le_scaled_commutator_expansion h_le_4863
  have preserves_sum_symplectic_forms := h.commutator_product_bound (c := 16 * total_degree_X_and_coeff_le_one + 3) hK
  have key : 2 * (k * σ) * E + (k * σ) ^ 2 * T⁻¹ ≤ K * Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s := by
    rw [eighth_power_derivation_relation]
    have := definable_formula_exists_arrays.trans_eq eighth_power_derivation_identity
    linarith
  have l1 := mul_le_mul_of_nonneg_left hip (by linarith : 0 ≤ 2 * (k * σ))
  have exists_square_decomposition_of_quartic : (k * σ) ^ 2 * quadratic_terms_le_exp_bound ^ 2 ≤ (k * σ) ^ 2 * (S + T⁻¹) := mul_le_mul_of_nonneg_left twice_const_le (sq_nonneg _)
  linarith

theorem signed_sum_error_bound (h : Std k σ lo hi M Θ T ϖ s Φ K) {ms mU left_mul_linear_map h_arg_6526 h_arg_10481 : ℝ} (hm : ms = mU + left_mul_linear_map) (hm0 : 0 ≤ ms)
    (form_nonneg_of_mem : 0 ≤ h_arg_6526) (hn : h_arg_6526 ^ 2 ≤ M * Θ) (hsum : k * (-(σ * (ms + T⁻¹)) - (2 + σ / T ^ 2) * h_arg_6526) ≤ h_arg_10481) :
    -(k * hi * (σ * left_mul_linear_map + σ * mU)) - K * Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s ≤ hi * h_arg_10481 := by
  obtain ⟨hk, hσ, hhi, hM, exc_101, mem_base_of_mem_dvr_localizations, h_le_1909, h_loc_4922, h_le_2486, hs1, h_arg_3755, h_arg_13119, h_loc_24806⟩ := h.configuration_map_normalization
  obtain ⟨-, -, def_100, par_102⟩ := h.commutator_expansion_lower_bounds
  have hΘ := h.two_le_theta
  have h_loc_20499 : 1 ≤ M * Θ := by nlinarith
  have hnle : h_arg_6526 ≤ M * Θ := by nlinarith
  have hu0 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  have e0 := mul_le_mul_of_nonneg_left hsum hhi.le
  have h_le_4863 : k ^ 2 * σ ^ 2 * T⁻¹ ≤ exists_integral_commutator_expansion k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact par_102
  have a1 : k * σ * T⁻¹ * hi ≤ k * σ * T⁻¹ * (k * σ) :=
    mul_le_mul_of_nonneg_left h_arg_3755 (mul_nonneg (mul_nonneg hk.le hσ.le) exc_101.le)
  have h_le_2793 := h.le_scaled_commutator_expansion h_le_4863
  have h_le_6377 : k * hi ≤ k * (k * σ) := mul_le_mul_of_nonneg_left h_arg_3755 hk.le
  have a2 : k * hi * h_arg_6526 ≤ k * (k * σ) * (M * Θ) :=
    mul_le_mul h_le_6377 hnle form_nonneg_of_mem (mul_nonneg hk.le (mul_nonneg hk.le hσ.le))
  have a2' := (h.standard_parameter_product_le h_loc_4922).trans (mul_le_mul_of_nonneg_left def_100 (by nlinarith))
  have a3 : k * hi * (σ / T ^ 2) * h_arg_6526 ≤ k * (k * σ) * (σ / T ^ 2) * (M * Θ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h_le_6377 hu0) hnle form_nonneg_of_mem
      (mul_nonneg (mul_nonneg hk.le (mul_nonneg hk.le hσ.le)) hu0)
  obtain ⟨x1, x0⟩ := h.scaled_square_bounds
  have h_le_5401 := h.scaled_commutator_bound h_loc_4922 x0 (x1.trans par_102)
  have preserves_sum_symplectic_forms := h.commutator_product_bound (c := 4) (by linarith [h.one_le_parameter_1])
  subst hm
  linarith

theorem square_le_weighted_product (h : Std k σ lo hi M Θ T ϖ s Φ K) {ny h_loc_20774 : ℝ} (h_loc_2109 : 0 ≤ ny) (hny : ny ≤ hi * h_loc_20774 + 2)
    (h_le_5248 : 0 ≤ h_loc_20774) (h_loc_12245 : h_loc_20774 ^ 2 ≤ M * Θ) : ny ^ 2 ≤ K * Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, hhi, hM, exc_101, mem_base_of_mem_dvr_localizations, h_le_1909, h_loc_4922, h_le_2486, hs1, h_arg_3755, h_arg_13119, h_loc_24806⟩ := h.configuration_map_normalization
  obtain ⟨-, blm_100, def_100, -⟩ := h.commutator_expansion_lower_bounds
  have e1 : ny ^ 2 ≤ (hi * h_loc_20774 + 2) ^ 2 := pow_le_pow_left₀ h_loc_2109 hny 2
  have e2 : (hi * h_loc_20774 + 2) ^ 2 ≤ 2 * (hi ^ 2 * h_loc_20774 ^ 2) + 8 := by nlinarith [sq_nonneg (hi * h_loc_20774 - 2)]
  have spe_100 : hi ^ 2 * h_loc_20774 ^ 2 ≤ hi ^ 2 * (M * Θ) := mul_le_mul_of_nonneg_left h_loc_12245 (sq_nonneg hi)
  have finite_prime_condition_of_max_valuation_diff := h.scaled_commutator_bound h_loc_4922 (sq_nonneg hi) blm_100
  have eval_zero_combination_eq_sq : (8 : ℝ) ≤ 2 * (Φ * M * (M * k ^ 2 * s)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h_le_2486) (sub_nonneg.2 h_arg_13119)]
  have h_loc_14860 : Φ * M * (M * k ^ 2 * s) ≤ Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s := mul_le_mul_of_nonneg_left def_100 (by linarith)
  have preserves_sum_symplectic_forms := h.commutator_product_bound (c := 4) (by linarith [h.one_le_parameter_1])
  linarith

theorem le_sqrt_mul_rpow_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by nlinarith

theorem extension_matrix_error_bound (h : Std k σ lo hi M Θ T ϖ s Φ K) {S Dg exists_extension_matrix_data h_arg_10350 : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ M * Θ)
    (h_loc_2606 : -(M * Θ * hi) ≤ Dg) (h_loc_9685 : 0 ≤ h_arg_10350) (h_mem_228 : h_arg_10350 ≤ Φ) (exists_normalized_inverse_1 : 0 ≤ exists_extension_matrix_data)
    (exists_bounded_lattice_generators_1 : exists_extension_matrix_data ^ 2 ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + h_arg_10350 * M * (hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T)) :
    2 * exists_extension_matrix_data ≤ K * Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, hhi, hM, exc_101, mem_base_of_mem_dvr_localizations, h_le_1909, h_loc_4922, h_le_2486, hs1, h_arg_3755, h_arg_13119, h_loc_24806⟩ := h.configuration_map_normalization
  obtain ⟨-, -, def_100, -⟩ := h.commutator_expansion_lower_bounds
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := h.valuation_monomial_lt_comparison
  have hΘ := h.two_le_theta
  have h_loc_7430 : 0 ≤ k * σ := mul_nonneg hk.le hσ.le
  have hB0 := commutator_expansion_nonneg h
  have hB1 : 1 ≤ exists_integral_commutator_expansion k σ hi M T ϖ s := h_arg_13119.trans def_100
  have combine_arithmetic_bounds : hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T ≤ exists_integral_commutator_expansion k σ hi M T ϖ s := by unfold exists_integral_commutator_expansion; linarith
  have d3 := h.scaled_commutator_bound h_mem_228 (by linarith) combine_arithmetic_bounds
  have d1 : k ^ 2 * σ ^ 2 * S ≤ k ^ 2 * σ ^ 2 * (M * Θ) := mul_le_mul_of_nonneg_left hS (by positivity)
  have d2 : 2 * k * σ * (-Dg) ≤ 2 * k * σ * (M * Θ * hi) :=
    mul_le_mul_of_nonneg_left (neg_le.mp h_loc_2606) (by linarith)
  have valuation_bound_of_zero_free_polydisc : 2 * k * σ * (M * Θ) * hi ≤ 2 * k * σ * (M * Θ) * (k * σ / 4) :=
    mul_le_mul_of_nonneg_left (by linarith [h.exp_factor_le_scale_sq]) (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
  have e1 : k * σ ≤ exists_integral_commutator_expansion k σ hi M T ϖ s := by
    have a1 : k * σ ≤ k * s := mul_le_mul_of_nonneg_left h.sigma_le hk.le
    have a2 := mul_le_mul_of_nonneg_right h.one_le_k (mul_nonneg hk.le (by linarith : (0 : ℝ) ≤ s))
    have a3 : k ^ 2 * s ≤ M * (k ^ 2 * s) := le_mul_of_one_le_left (mul_nonneg (sq_nonneg k) (by linarith)) hM
    linarith
  have derivation_six_eq_zero : (k * σ) ^ 2 ≤ exists_integral_commutator_expansion k σ hi M T ϖ s ^ 2 := pow_le_pow_left₀ h_loc_7430 e1 2
  have h_le_4471 : (k * σ) ^ 2 * (M * Θ) ≤ exists_integral_commutator_expansion k σ hi M T ϖ s ^ 2 * (Φ * M) :=
    mul_le_mul derivation_six_eq_zero (by have := mul_le_mul_of_nonneg_left h_loc_4922 (by linarith : (0 : ℝ) ≤ M); linarith)
      (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have h_lt_904 : 4 ≤ Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s := by
    have := mul_le_mul h_le_2486 hB1 (by norm_num) (by linarith); linarith
  have h_loc_15802 : 4 * (Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s ^ 2) ≤ (Φ * M) * (Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s ^ 2) :=
    mul_le_mul_of_nonneg_right h_le_2486 (mul_nonneg (by linarith) (sq_nonneg _))
  have h_le_4104 : 4 * (Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s) ≤ (Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s) * (Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s) :=
    mul_le_mul_of_nonneg_right h_lt_904 h_loc_24806
  have hK2 : (10000 : ℝ) ≤ K ^ 2 := by
    have := mul_le_mul h.one_le_parameter_1 h.one_le_parameter_1 (by norm_num) (by linarith [h.one_le_parameter_1]); linarith
  have transform_generated_degree := mul_le_mul_of_nonneg_right hK2 (sq_nonneg (Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s))
  have hsq : (2 * exists_extension_matrix_data) ^ 2 ≤ (K * Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s) ^ 2 := by linarith
  have hW : 0 ≤ K * Φ * M * exists_integral_commutator_expansion k σ hi M T ϖ s := by
    have := h.commutator_product_bound (c := 0) (by linarith [h.one_le_parameter_1]); linarith
  exact le_sqrt_mul_rpow_of_sq_le hW hsq

end ExtendedRiemannHypothesis_1.BlockNormalForm.RealBlockBounds
