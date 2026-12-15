import P.PadicComplexValuation_M64480
import P.ExistsAnalyticInverseAdd_M29672
import P.ExistsCombinedThetaData_M07912

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PolynomialMatrix_4.AnalyticDegreeBounds
open SiegelGeometry Finset Matrix Complex Metric LinearApproximation.A
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison)
open SiegelGeometry.N (admissible_witt_coordinate)
open scoped ContDiff
variable {g : ℕ}

theorem genus_bound_estimates (g : ℕ) : 4 * ((g + 1 : ℝ) ^ (g + 1) * 4 ^ g) ^ 2 ≤ o153732 g ∧ (7 * g + 1 : ℝ) ^ g ≤ o153732 g ∧
    4 * ((g + 1 : ℝ) * 4 ^ g) ≤ o153732 g ∧ (16 : ℝ) ≤ o153732 g := by
  have h1 : 4 * ((g + 1) * 4 ^ g) ≤ o153732 g := le_trans (Nat.mul_le_mul_left 4 ((Nat.mul_le_mul_right _
    (Nat.le_self_pow (Nat.succ_ne_zero g) _)).trans (Nat.le_self_pow two_ne_zero _))) (scale_separation_estimates_1 g).1
  have h2 : 2 ^ 4 ≤ o153732 g := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h3 : _ ≤ o153732 g := (scale_separation_estimates_1 g).1
  have h4 : _ ≤ o153732 g := (scale_separation_estimates_1 g).2
  exact ⟨by exact_mod_cast h3, by exact_mod_cast h4, by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem norm_sym_entry_le (v : invariant_forms_submodule g) {i j : Fin g} (h : i ≤ j) : sym v i j = v ⟨(i, j), h⟩ := dif_pos h

theorem sym_comm (v : invariant_forms_submodule g) (i j : Fin g) : sym v i j = sym v j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [norm_sym_entry_le v h.le]; symm; exact dif_neg h.not_ge
  · rfl
  · rw [norm_sym_entry_le v h.le]; exact dif_neg h.not_ge

theorem exists_symmetric_entry_index (i j : Fin g) : ∃ p, ∀ v : invariant_forms_submodule g, sym v i j = v p :=
  (le_total i j).elim (fun h => ⟨_, fun v => norm_sym_entry_le v h⟩) fun h => ⟨_, fun v => (sym_comm v i j).trans (norm_sym_entry_le v h)⟩

theorem real_part_theta_data (t : BoundedCoefficientFamily g → ℝ) (p : right_index_finset g) : (exists_combined_theta_data t p).re = indexed_univariate_polynomial p t := by simp [exists_combined_theta_data]
theorem theta_data_im (t : BoundedCoefficientFamily g → ℝ) (p : right_index_finset g) : (exists_combined_theta_data t p).im = derivation_expansion_with_integral_remainder p.1.1 p.1.2 t := by simp [exists_combined_theta_data]

theorem normalized_frame_valuation_bound {t : BoundedCoefficientFamily g → ℝ} {u : invariant_forms_submodule g} (h1 : ∀ p, indexed_univariate_polynomial p t = (u p).re) (h2 : ∀ i j, i ≤ j → derivation_expansion_with_integral_remainder i j t = analytic_jet_coordinates u i j) : exists_combined_theta_data t = u :=
  funext fun p => Complex.ext ((real_part_theta_data t p).trans (h1 p)) ((theta_data_im t p).trans ((h2 _ _ p.2).trans (congrArg im (norm_sym_entry_le u p.2))))

theorem jet_remainder_le {t : BoundedCoefficientFamily g → ℝ} {v : invariant_forms_submodule g} {ρ : ℝ} (h : v ∈ closedBall (exists_combined_theta_data t) ρ) (i j : Fin g) : |analytic_jet_coordinates v i j - derivation_expansion_with_integral_remainder i j t| ≤ ρ := by
  wlog l : i ≤ j generalizing i j
  · have := this j i (le_of_not_ge l)
    rwa [analytic_jet_coordinates, sym_comm, derivation_expansion_with_integral_remainder, weighted_matrix_symmetric] at this
  rw [analytic_jet_coordinates, norm_sym_entry_le v l, ← theta_data_im t ⟨(i, j), l⟩, ← sub_im]
  exact (abs_im_le_norm _).trans ((norm_le_pi_norm (v - exists_combined_theta_data t) _).trans (mem_closedBall_iff_norm.1 h))

theorem exists_reduced_jet_bound {t : BoundedCoefficientFamily g → ℝ} {v : invariant_forms_submodule g} (h : v ∈ closedBall (exists_combined_theta_data t) (1 / (o153732 g : ℝ) ^ 3)) :
    v ∈ ReductionCompatible g ∧ ∀ i, exists_continuous_polynomial_divided_difference i t ≤ 2 * analytic_jet_coordinates v i i := by
  obtain ⟨a, b, c, d⟩ := mab_100 (Y := analytic_jet_coordinates v) (exists_universal_support_polynomial t) (one_le_pow₀ (by norm_num)) (exists_uniform_section_bound t) (genus_bound_estimates g).1 (jet_remainder_le h)
  refine ⟨⟨b, c, d, fun p => ?_⟩, a⟩
  have h1 := (abs_re_le_norm _).trans ((norm_le_pi_norm (v - exists_combined_theta_data t) p).trans (mem_closedBall_iff_norm.1 h))
  have h2 : 1 / (o153732 g : ℝ) ^ 3 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith [(genus_bound_estimates g).2.2.2])) (by positivity)
  rw [Pi.sub_apply, sub_re, real_part_theta_data] at h1
  linarith [abs_sub_abs_le_abs_sub (v p).re (indexed_univariate_polynomial p t), show |indexed_univariate_polynomial p t| < 1 from abs_intertwiner_lt_one _]

theorem quadratic_coordinate_estimate {v Δ : invariant_forms_submodule g} {a : ℝ} (a0 : 0 ≤ a) (h : ∀ p : right_index_finset g, ‖Δ p‖ ≤ a * min (analytic_jet_coordinates v p.1.1 p.1.1) (analytic_jet_coordinates v p.1.2 p.1.2) ^ 2) :
    nhds_within_eq_of_generation_bounds v Δ ≤ (o153732 g : ℝ) ^ 2 / 2 * a := by
  refine (sum_le_card_nsmul _ _ a fun p _ => div_le_of_le_mul₀ (sq_nonneg _) a0 (h p)).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (card_indicator_decomposition_le g)).trans ?_) a0
  have h1 := (genus_bound_estimates g).2.2.1
  have h2 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have h3 : (0 : ℝ) ≤ g := g.cast_nonneg
  have h4 : 4 * (g : ℝ) ≤ o153732 g := by nlinarith
  push_cast
  nlinarith

theorem scaled_neighborhood_bound_le_half {v Δ : invariant_forms_submodule g} (wed_100 : v ∈ ReductionCompatible g) {a : ℝ} (a0 : 0 ≤ a) (h : ∀ p, ‖Δ p‖ ≤ a) : 1 / (o153732 g : ℝ) ^ 4 * nhds_within_eq_of_generation_bounds v Δ ≤ 1 / 2 * a := by
  have is_compatible_lie_extension : (0 : ℝ) < o153732 g := by linarith [(genus_bound_estimates g).2.2.2]
  refine (mul_le_mul_of_nonneg_left (quadratic_coordinate_estimate (a := a * (o153732 g : ℝ) ^ 2) (by positivity) fun p => (h p).trans ?_)
    (by positivity)).trans_eq (by field_simp)
  rw [mul_assoc, ← mul_pow, mul_min_of_nonneg _ _ is_compatible_lie_extension.le]
  exact le_mul_of_one_le_right a0 (one_le_pow₀ (le_min (wed_100.1 _).le (wed_100.1 _).le))

theorem cont_diff_combined_theta_data (p : right_index_finset g) : ContDiff ℝ ω fun t => exists_combined_theta_data t p :=
  cont_diff_of_re_im (by simp only [real_part_theta_data]; exact cont_diff_of_mem_word_power (exists_analytic_coordinate_list g).2 (weight_pow_le (automorphic_term_mem_directional_data (.inl p))))
    (by simp only [theta_data_im]; exact cont_diff_of_mem_word_power (exists_analytic_coordinate_list g).2 (fg_adjoin_and_is_transcendence_basis (List.subset_append_right _ (period_coordinate_list g)) (integral_remainder_mem p.1.1 p.1.2)))

theorem exists_column_choice_for_det_product {ψ : invariant_forms_submodule g → invariant_forms_submodule g} {δ : right_index_finset g → invariant_forms_submodule g → invariant_forms_submodule g} (hs : ∀ p, IsTerm (fun _ => 1 / (o153732 g : ℝ) ^ 4) fun v => ψ v p)
    (hd : ∀ k, ∀ v ∈ ReductionCompatible g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1) :
    ∃ T : (BoundedCoefficientFamily g → ℝ) → invariant_forms_submodule g, ContDiff ℝ ω T ∧ (∀ t, T t ∈ ReductionCompatible g ∧ T t + ψ (T t) = exists_combined_theta_data t) ∧
      (∀ p, admissible_witt_coordinate p → ∃ t, sym (T t) = p) ∧
      (∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => exists_combined_theta_data t k) t ξ • δ k (T t)) ∧
      ∀ t ξ Λ, 0 ≤ Λ → (∀ p, |fderiv ℝ (indexed_univariate_polynomial p) t ξ| ≤ Λ) → (∀ i j, |fderiv ℝ (exists_fixed_tripotent_of_idempotent i j) t ξ| ≤ Λ) →
        (∀ k : Fin g, |fderiv ℝ (eval_product_coeff_relation (k + 1)) t ξ| ≤ Λ) → nhds_within_eq_of_generation_bounds (T t) (fderiv ℝ T t ξ) ≤ (o153732 g : ℝ) ^ 7 * Λ := by
  obtain ⟨-, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := genus_bound_estimates g
  have is_compatible_lie_extension : (0 : ℝ) < o153732 g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have symmetric_shear_conjugation : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ o153732 g := by nlinarith
  have coordinate_bounds_double_dim : 3 * (g : ℝ) + 1 ≤ o153732 g := by nlinarith
  have e0 : 0 < 1 / (o153732 g : ℝ) ^ 4 := by positivity
  have e1 : 1 / (o153732 g : ℝ) ^ 3 = o153732 g * (1 / (o153732 g : ℝ) ^ 4) := by field_simp
  have e2 : (o153732 g : ℝ) ^ 2 * ((o153732 g : ℝ) ^ 2 * (1 / (o153732 g : ℝ) ^ 4)) = 1 := by field_simp
  have ana_103 : ∀ v ∈ ReductionCompatible g, AnalyticAt ℂ ψ v := fun v wed_100 => AnalyticAt.pi fun p => (hs p v wed_100).1
  have dp : ∀ v ∈ ReductionCompatible g, ∀ Δ p, ‖fderiv ℂ ψ v Δ p‖ ≤ 1 / (o153732 g : ℝ) ^ 4 * nhds_within_eq_of_generation_bounds v Δ := fun v wed_100 Δ p => by
    rw [show fderiv ℂ ψ v = _ from fderiv_pi fun p => (hs p v wed_100).1.differentiableAt]
    exact (hs p v wed_100).2.2 Δ
  have hf : ∀ v ∈ ReductionCompatible g, ∀ Δ, ‖fderiv ℂ ψ v Δ‖ ≤ 1 / 2 * ‖Δ‖ := fun v wed_100 Δ => (pi_norm_le_iff_of_nonneg (by positivity)).2
    fun p => (dp v wed_100 Δ p).trans (scaled_neighborhood_bound_le_half wed_100 (norm_nonneg _) (norm_le_pi_norm Δ))
  have cont_diff_at_smul_fderiv_apply : ∀ v ∈ ReductionCompatible g, ‖ψ v‖ ≤ 1 / (o153732 g : ℝ) ^ 4 := fun v wed_100 => (pi_norm_le_iff_of_nonneg e0.le).2 fun p => (hs p v wed_100).2.1
  obtain ⟨τ, hτ⟩ := exi_104 (R := ReductionCompatible g) (ψ := ψ) (ρ := 1 / (o153732 g : ℝ) ^ 3) (by positivity) fun v wed_100 =>
    ⟨ana_103 v wed_100, (cont_diff_at_smul_fderiv_apply v wed_100).trans (by rw [e1]; nlinarith), hf v wed_100⟩
  replace hτ := fun t => hτ (exists_combined_theta_data t) fun v wed_100 => (exists_reduced_jet_bound wed_100).1
  have uniform_bound_self_adjoint_integral_matrix : ContDiff ℝ ω (exists_combined_theta_data (g := g)) := contDiff_pi.2 cont_diff_combined_theta_data
  have Adj_100 := cont_diff_comp_analytic (fun t => (hτ t).1) uniform_bound_self_adjoint_integral_matrix
  have monomial_parameter_count_condition := fun t => exists_reduced_jet_bound (hτ t).2.1
  have key : ∀ t ξ, fderiv ℝ (fun t => τ (exists_combined_theta_data t)) t ξ + fderiv ℂ ψ (τ (exists_combined_theta_data t)) (fderiv ℝ (fun t => τ (exists_combined_theta_data t)) t ξ) =
      fun k => fderiv ℝ (fun t => exists_combined_theta_data t k) t ξ := fun t ξ => by
    have d := Adj_100.differentiable (by simp) t
    have c := fderiv_complex_comp_real (T := fun t => τ (exists_combined_theta_data t)) (ana_103 _ (monomial_parameter_count_condition t).1).differentiableAt d ξ
    rw [← c.2, ← ContinuousLinearMap.add_apply, ← fderiv_fun_add d c.1, funext fun t => (hτ t).2.2.1,
      show fderiv ℝ (fun t => exists_combined_theta_data t) t = _ from fderiv_pi fun p => (cont_diff_combined_theta_data p).differentiable (by simp) t]
    rfl
  refine ⟨_, Adj_100, fun t => ⟨(monomial_parameter_count_condition t).1, (hτ t).2.2.1⟩, ?_, fun t ξ => injective_identity_add_contraction (hf _ (monomial_parameter_count_condition t).1) ?_, fun t ξ Λ h_loc_11639 h1 h2 h3 => ?_⟩
  · rintro p ⟨⟨s1, -⟩, s2, ν, d, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩
    have sp : sym (scalar_tower_polynomial_comparison p) = p := Matrix.ext fun i j => (le_total i j).elim (fun h => norm_sym_entry_le _ h) fun h =>
      (sym_comm _ i j).trans ((norm_sym_entry_le _ h).trans (s1.apply i j))
    have u : EquivariantThetaMap ν := ⟨a1, a2, fun i j => by
      rcases lt_trichotomy i j with h | rfl | h
      exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
    have frame_residual : ∀ i j, analytic_jet_coordinates (scalar_tower_polynomial_comparison p) i j = matrix_mul_vec_eq_twice_component ν d i j := fun i j => by
      rw [analytic_jet_coordinates, sp, ← transpose_mul_diagonal_mul_apply, ← a7]; rfl
    have analytic_at_of_local_condition := theta_entry_eq_scaled u le_one_sub_inv_mul fun i j _ => frame_residual i j
    obtain ⟨t0, evr_100, blm_100, def_100⟩ := reduced_matrix_estimate (Y := analytic_jet_coordinates (scalar_tower_polynomial_comparison p)) (η := 0) (fun q => (scalar_tower_polynomial_comparison p q).re)
      (fun q => (s2 _ _).trans_lt (by norm_num)) a1 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack (fun i => by linarith [le_one_sub_inv_mul i]) fun i j h => by simp [analytic_at_of_local_condition i j h]
    have e := normalized_frame_valuation_bound evr_100 def_100
    have coordinate_function_1 : scalar_tower_polynomial_comparison p ∈ ReductionCompatible g := (exists_reduced_jet_bound (t := t0) (by rw [e]; exact mem_closedBall_self (by positivity))).1
    have nb : scalar_tower_polynomial_comparison p + ψ (scalar_tower_polynomial_comparison p) ∈ closedBall (exists_combined_theta_data t0) (1 / (o153732 g : ℝ) ^ 4) := by
      rw [e, mem_closedBall, dist_self_add_left]; exact cont_diff_at_smul_fderiv_apply _ coordinate_function_1
    have dl : ∀ i, 8 * (o153732 g * (1 / (o153732 g : ℝ) ^ 4)) ≤ d i := fun i => by
      have := (exists_uniform_section_bound t0).one i
      simp only [blm_100, analytic_at_of_local_condition i i le_rfl, a1, mul_one] at this
      refine le_of_mul_le_mul_left ?_ is_compatible_lie_extension
      have k : 0 < (o153732 g : ℝ) ^ 2 * (1 / (o153732 g : ℝ) ^ 4) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right cN (le_one_sub_inv_mul i).le, mul_le_mul_of_nonneg_right (show 2 ≤ (o153732 g : ℝ) ^ 2 by nlinarith) k.le]
    have η := mul_le_mul_of_nonneg_right power_growth_estimate_of_le_pow e0.le
    obtain ⟨t, c1, -, curve_point_vanishing_of_fiber_hypotheses⟩ := reduced_matrix_estimate (Y := analytic_jet_coordinates (scalar_tower_polynomial_comparison p + ψ (scalar_tower_polynomial_comparison p))) (fun q => ((scalar_tower_polynomial_comparison p + ψ (scalar_tower_polynomial_comparison p)) q).re) (fun q => by
        have shifted_commutator_sandwich_eq_zero := (abs_re_le_norm _).trans ((norm_le_pi_norm _ q).trans (cont_diff_at_smul_fderiv_apply _ coordinate_function_1))
        have mul_106 : 1 / (o153732 g : ℝ) ^ 4 < 1 / 2 := one_div_lt_one_div_of_lt two_pos
          (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
        rw [Pi.add_apply, add_re]
        exact (abs_add_le _ _).trans_lt (by linarith [show |(scalar_tower_polynomial_comparison p q).re| ≤ 1 / 2 from s2 _ _])) a1 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack dl
      fun i j h => (upper_triangular_error_bound u dl (by positivity) e0.le (fun i j h => by rw [← frame_residual, ← def_100 i j h]; exact jet_remainder_le nb i j)
        (η.trans (by linarith [mul_pos is_compatible_lie_extension e0])) i j h).trans η
    exact ⟨t, (congrArg sym ((hτ t).2.2.2 _ coordinate_function_1 (normalized_frame_valuation_bound c1 curve_point_vanishing_of_fiber_hypotheses).symm)).trans sp⟩
  · rw [key, map_sum, ← sum_add_distrib]
    simp only [map_smul, ← smul_add, hd _ _ (monomial_parameter_count_condition t).1]
    exact pi_eq_sum_univ' _
  · have k := key t ξ
    have wei_121 : ∀ Δ, 0 ≤ nhds_within_eq_of_generation_bounds (τ (exists_combined_theta_data t)) Δ := fun Δ => sum_nonneg fun _ _ => by positivity
    generalize fderiv ℝ (fun t => τ (exists_combined_theta_data t)) t ξ = Δ at k ⊢
    have shifted_commutator_sandwich_eq_zero := scaled_neighborhood_bound_le_half (monomial_parameter_count_condition t).1 (mul_nonneg e0.le (wei_121 Δ)) (dp _ (monomial_parameter_count_condition t).1 Δ)
    have mul_106 : nhds_within_eq_of_generation_bounds (τ (exists_combined_theta_data t)) Δ ≤ nhds_within_eq_of_generation_bounds (τ (exists_combined_theta_data t)) (Δ + fderiv ℂ ψ (τ (exists_combined_theta_data t)) Δ) + nhds_within_eq_of_generation_bounds (τ (exists_combined_theta_data t)) (fderiv ℂ ψ (τ (exists_combined_theta_data t)) Δ) := by
      simp only [nhds_within_eq_of_generation_bounds, ← sum_add_distrib, ← add_div]
      exact sum_le_sum fun p _ => div_le_div_of_nonneg_right (norm_le_add_norm_add _ _) (sq_nonneg _)
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := quadratic_coordinate_estimate (v := τ (exists_combined_theta_data t)) (Δ := fun k => fderiv ℝ (fun t => exists_combined_theta_data t k) t ξ) (a := (o153732 g : ℝ) ^ 5 * Λ)
      (by positivity) fun p => by
        have transfer_definable_iff_from_distinguished_model : ∀ {f : LinearApproximation.Mie_100 (BoundedCoefficientFamily g)} {D}, f ∈ LinearApproximation.W (exponential_coordinate_list g) ^ D → DifferentiableAt ℝ f t := fun h =>
          ((cont_diff_of_mem_word_power (exists_analytic_coordinate_list g).2 h).differentiable (by simp)) t
        refine (norm_fderiv_complex_le (x := indexed_univariate_polynomial p) (transfer_definable_iff_from_distinguished_model (weight_pow_le (automorphic_term_mem_directional_data (.inl p)))) (transfer_definable_iff_from_distinguished_model (fg_adjoin_and_is_transcendence_basis (List.subset_append_right _ (period_coordinate_list g))
          (integral_remainder_mem p.1.1 p.1.2)))).trans ((add_le_add (h1 p) (fderiv_comparison_bound h2 h3 _ _)).trans ?_)
        have g1 := (exists_uniform_section_bound t).one p.1.1
        have m : 4 ^ g * exists_continuous_polynomial_divided_difference p.1.1 t ≤ (o153732 g : ℝ) ^ 2 * min (analytic_jet_coordinates (τ (exists_combined_theta_data t)) p.1.1 p.1.1) (analytic_jet_coordinates (τ (exists_combined_theta_data t)) p.1.2 p.1.2) := by
          have : ∀ j, p.1.1 ≤ j → 4 ^ g * exists_continuous_polynomial_divided_difference p.1.1 t ≤ (o153732 g : ℝ) ^ 2 * analytic_jet_coordinates (τ (exists_combined_theta_data t)) j j := fun j hj => by
            have bracket_quadratic_form_le := mul_le_mul_of_nonneg_left ((exists_uniform_section_bound t).le _ j hj) (zero_le_one.trans c1)
            have definable_formula_exists_arrays := mul_le_mul_of_nonneg_left ((monomial_parameter_count_condition t).2 j) (sq_nonneg (o153732 g : ℝ))
            have eva_104 := mul_le_mul_of_nonneg_right (show 2 * ((4 : ℝ) ^ g * 4 ^ g) ≤ (o153732 g : ℝ) ^ 2 by nlinarith) ((exists_uniform_section_bound t).pos j).le
            linarith
          rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
          exact le_min (this _ le_rfl) (this _ p.2)
        generalize 4 ^ g * exists_continuous_polynomial_divided_difference p.1.1 t = A at g1 m ⊢
        generalize min (analytic_jet_coordinates (τ (exists_combined_theta_data t)) p.1.1 p.1.1) (analytic_jet_coordinates (τ (exists_combined_theta_data t)) p.1.2 p.1.2) = y at m ⊢
        have bracket_quadratic_form_le := mul_le_mul_of_nonneg_right (one_le_pow₀ g1 (n := 2)) h_loc_11639
        have definable_formula_exists_arrays := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans g1) m 2) h_loc_11639
        have eva_104 := mul_le_mul coordinate_bounds_double_dim definable_formula_exists_arrays (by positivity) is_compatible_lie_extension.le
        linarith
    rw [k] at mul_106
    rw [mul_left_comm] at shifted_commutator_sandwich_eq_zero
    linarith [le_of_mul_le_mul_left shifted_commutator_sandwich_eq_zero e0]

end PolynomialMatrix_4.AnalyticDegreeBounds
