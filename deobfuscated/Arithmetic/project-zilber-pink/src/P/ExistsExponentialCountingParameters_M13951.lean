import Mathlib

set_option autoImplicit false
namespace ArithmeticAlgebra.PolynomialMatrixSubspaces

theorem sum_height_le {h h' R β U P : ℝ} (h_ne_zero_720 : 0 ≤ β) (threshold_subspace_1 : 0 ≤ U) (scaled_corrections_mem_valuation_subring : 1 ≤ P) (e : 14 * P ^ 4 * β = h + h' + R)
    (e1 : R ≤ P * β + U) (e2 : h' ≤ P * (R + β + U)) (spe_100 : h ≤ P * (R + P * β + U + P * h')) : h + h' ≤ 14 * P ^ 4 * U := by
  have P0 : 0 ≤ P := by linarith
  have up : ∀ x, 0 ≤ x → x ≤ P * x := fun x u => le_mul_of_one_le_left u scaled_corrections_mem_valuation_subring
  have scaled_det_eq_of_mem_span : ∀ {x y}, x ≤ y → P * x ≤ P * y := fun u => mul_le_mul_of_nonneg_left u P0
  have s0 := up (β + U) (by linarith)
  have a0 : P * β + U ≤ P * (β + U) := by linarith [up U threshold_subspace_1]
  have a2 : h' ≤ P * (2 * (P * (β + U))) := e2.trans (scaled_det_eq_of_mem_span (by linarith))
  have a3 := spe_100.trans (scaled_det_eq_of_mem_span (show _ ≤ 4 * (P * (P * (P * (β + U)))) by linarith [scaled_det_eq_of_mem_span a2, scaled_det_eq_of_mem_span s0, scaled_det_eq_of_mem_span (scaled_det_eq_of_mem_span s0)]))
  linarith [scaled_det_eq_of_mem_span s0, scaled_det_eq_of_mem_span (scaled_det_eq_of_mem_span s0), scaled_det_eq_of_mem_span (scaled_det_eq_of_mem_span (scaled_det_eq_of_mem_span s0))]

theorem exists_exponential_counting_parameters {h h' hM L s σ δ U W Y lL continuous_dbar_norm_sq_sum coeff_add_2 H X β : ℝ} {c Q : ℕ} (h0 : 0 ≤ h) (h1 : 0 ≤ h') (h_loc_19327 : 0 ≤ L) (dedekind_valuation_condition_1 : 1 ≤ U) (eventually_zero_of_wronskian_eq_zero : 0 ≤ W)
    (H0 : 0 ≤ H) (s0 : 0 ≤ s) (h_arg_2203 : s ≤ δ) (h_le_8259 : 1 ≤ δ) (h_arg_9126 : δ ≤ U * X) (commutator_eq_pairing_smul : H + 2 ≤ X) (l1 : lL ≤ U) (c2 : continuous_dbar_norm_sq_sum ≤ 2) (cH : coeff_add_2 ≤ H)
    (hY : Y = W * δ ^ (2 * c)) (hβ : β = 14 * (1 + U + U ^ 3 * (1 + 4 * U)) ^ 4) (hσ : σ ≤ (1 + 4 * U) / β)
    (bracket_quadratic_form_le : 2 * U * β * (6 + U ^ 3 * (1 + W)) ≤ Q) (definable_formula_exists_arrays : 2 * c + 2 + 1 ≤ Q) (eva_104 : U + 1 ≤ Q)
    (e1 : L ≤ continuous_dbar_norm_sq_sum * δ ^ 2 + (s * (3 * (H + U) + 1) + U ^ 3 * ((h + h' + L) * σ + s * (lL + Y))))
    (e2 : h' ≤ U * (L + ((h + h' + L) / β + Y) + δ ^ 2)) (finite_prime_condition_of_max_valuation_diff : hM ≤ U * (h' + 1))
    (spe_100 : h ≤ U * (L + U * ((h + h' + L) / β + Y) + δ + (coeff_add_2 + hM))) : h ≤ (Q * X) ^ Q ∧ hM ≤ (Q * X) ^ Q := by
  have threshold_subspace_1 : 0 ≤ U := by linarith
  have exists_minor_with_bounded_coordinates_1 : 1 ≤ X := by linarith
  have complex_submonoid : U ≤ U ^ 3 := le_self_pow₀ dedekind_valuation_condition_1 three_ne_zero
  have pol_105 : 0 ≤ Y := by rw [hY]; positivity
  have d1 : H + 2 * U ≤ U * X := by nlinarith [mul_le_mul_of_nonneg_left commutator_eq_pairing_smul threshold_subspace_1, le_mul_of_one_le_left H0 dedekind_valuation_condition_1]
  have d2 : U * X ≤ Q * X := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have d3 : (Q : ℝ) ≤ Q * X := le_mul_of_one_le_right (Nat.cast_nonneg _) exists_minor_with_bounded_coordinates_1
  generalize U * X = D at h_arg_9126 d1 d2
  have D1 : 1 ≤ D := h_le_8259.trans h_arg_9126
  have symmetric_shear_conjugation : Q * D ^ (2 * c + 2) ≤ (Q * X) ^ Q := (mul_le_mul d3 (pow_le_pow_left₀ (by linarith) d2 _) (by positivity)
    (by linarith)).trans ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ (D1.trans d2) definable_formula_exists_arrays))
  have g1 : D ^ 2 ≤ D ^ (2 * c + 2) := pow_le_pow_right₀ D1 le_add_self
  have g2 : δ * Y ≤ W * D ^ (2 * c + 2) := by
    rw [hY, mul_left_comm, ← pow_succ']
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by linarith) h_arg_9126 _).trans (pow_le_pow_right₀ D1 (by omega))) eventually_zero_of_wronskian_eq_zero
  have lift_compatibility_of_intertwining : D ≤ D ^ 2 := le_self_pow₀ D1 two_ne_zero
  have level_subgroup_of_matrix_and_polynomial : δ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) h_arg_9126 2
  generalize D ^ (2 * c + 2) = G at symmetric_shear_conjugation g1 g2
  generalize (Q * X : ℝ) ^ Q = T at symmetric_shear_conjugation
  have extend_with_witnesses : 1 ≤ G := by linarith
  have mixed_anticommutator_eq_scaled_delta : Y ≤ W * G := (le_mul_of_one_le_left pol_105 h_le_8259).trans g2
  have wei_121 : 0 ≤ W * G := pol_105.trans mixed_anticommutator_eq_scaled_delta
  have h_loc_14320 : ∀ x, x ≤ D → s * x ≤ G := fun x u => (mul_le_mul_of_nonneg_left u s0).trans
    ((mul_le_mul_of_nonneg_right (h_arg_2203.trans h_arg_9126) (by linarith)).trans ((sq D).symm.trans_le g1))
  have z0 : 0 ≤ U ^ 3 * G := by positivity
  have map_zeta_ratio_inv_action := mul_le_mul_of_nonneg_left (add_le_add (h_loc_14320 lL (by linarith)) ((mul_le_mul_of_nonneg_right h_arg_2203 pol_105).trans g2)) (threshold_subspace_1.trans complex_submonoid)
  have determinant_product_equations_of_fintype := h_loc_14320 ((3 * (H + U) + 1) / 4) (by linarith)
  have unit_equation_ratio_height_le := mul_le_mul_of_nonneg_right c2 (sq_nonneg δ)
  have four_tuple_coordinates := mul_le_mul complex_submonoid mixed_anticommutator_eq_scaled_delta pol_105 (threshold_subspace_1.trans complex_submonoid)
  have h_loc_6351 := le_mul_of_one_le_left pol_105 dedekind_valuation_condition_1
  obtain ⟨Z, int_109⟩ : ∃ Z, Z = (6 + U ^ 3 * (1 + W)) * G := ⟨_, rfl⟩
  have shifted_commutator_sandwich_eq_zero : continuous_dbar_norm_sq_sum * δ ^ 2 + s * (3 * (H + U) + 1) + U ^ 3 * (s * (lL + Y)) ≤ Z := by rw [int_109]; linarith
  have mul_106 : Y + δ ^ 2 ≤ Z := by rw [int_109]; linarith
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : U * Y + δ + coeff_add_2 + U ≤ Z := by rw [int_109]; linarith
  have scaled_product_le_scaled_sq : 2 * U * β * Z ≤ T := by
    rw [int_109, ← mul_assoc]; exact (mul_le_mul_of_nonneg_right bracket_quadratic_form_le (by linarith)).trans symmetric_shear_conjugation
  have rational_matrix_subspace_power_bounds : 1 ≤ Z := by linarith [one_le_pow₀ h_le_8259 (n := 2)]
  have p0 : 0 ≤ U ^ 3 * (1 + 4 * U) := by positivity
  obtain ⟨P, hP⟩ : ∃ P, 1 + U + U ^ 3 * (1 + 4 * U) = P := ⟨_, rfl⟩
  rw [hP] at hβ
  have scaled_corrections_mem_valuation_subring : 1 ≤ P := by linarith
  have SubobjectUltraproduct : U ≤ P := by linarith
  have h_le_6287 : 1 ≤ β := by linarith [one_le_pow₀ scaled_corrections_mem_valuation_subring (n := 4)]
  have adjoint_relation_of_local_coordinates : 0 ≤ h + h' + L := by linarith
  have exi_122 : 0 ≤ (h + h' + L) / β := by positivity
  have evr_100 : U ^ 3 * ((h + h' + L) * σ) ≤ P * ((h + h' + L) / β) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hσ adjoint_relation_of_local_coordinates) (threshold_subspace_1.trans complex_submonoid)).trans
      ((show _ = U ^ 3 * (1 + 4 * U) * ((h + h' + L) / β) by ring).trans_le (mul_le_mul_of_nonneg_right (by linarith) exi_122))
  have blm_100 : β * ((h + h' + L) / β) = h + h' + L := mul_div_cancel₀ _ (by linarith)
  generalize (h + h' + L) / β = b at e2 spe_100 exi_122 evr_100 blm_100
  have def_100 := mul_le_mul_of_nonneg_right SubobjectUltraproduct exi_122
  have par_102 := mul_le_mul_of_nonneg_right SubobjectUltraproduct h1
  have auxiliary_height_bound := mul_nonneg threshold_subspace_1 exi_122
  have polynomial_matrix_data_1 := mul_nonneg threshold_subspace_1 h1
  have r := sum_height_le (U := Z) exi_122 (by linarith) scaled_corrections_mem_valuation_subring (hβ ▸ blm_100) (by linarith)
    (e2.trans ((mul_le_mul_of_nonneg_left (by linarith) threshold_subspace_1).trans (mul_le_mul_of_nonneg_right SubobjectUltraproduct (by linarith))))
    (spe_100.trans ((mul_le_mul_of_nonneg_left (by linarith) threshold_subspace_1).trans (mul_le_mul_of_nonneg_right SubobjectUltraproduct (by linarith))))
  rw [← hβ] at r
  have r1 := one_le_mul_of_one_le_of_one_le h_le_6287 rational_matrix_subspace_power_bounds
  have r2 := le_mul_of_one_le_left (zero_le_one.trans r1) dedekind_valuation_condition_1
  have add_le_mul_add_div := mul_le_mul_of_nonneg_left (show h' + 1 ≤ 2 * (β * Z) by linarith) threshold_subspace_1
  exact ⟨by linarith, by linarith⟩
end ArithmeticAlgebra.PolynomialMatrixSubspaces
