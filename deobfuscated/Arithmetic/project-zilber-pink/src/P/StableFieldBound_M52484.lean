import P.ExistsColumnChoiceForDetProduct_M15701
import P.DirectionEqZeroOfDerivZero_M81299

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PolynomialMatrix_4.AnalyticDegreeBounds
open SiegelGeometry Finset Matrix Complex Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison)
open scoped ContDiff
variable {g : ℕ}

def witt_lift_condition (τ : WittCoordinateLift g) : Prop := τ.IsSymm ∧ (∀ i j, |(τ i j).re| ≤ 3 / 4) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 3 / 4) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν

variable {ψ : invariant_forms_submodule g → invariant_forms_submodule g} {T : (BoundedCoefficientFamily g → ℝ) → invariant_forms_submodule g}

theorem analytic_contraction_bounds (hs : ∀ p, IsTerm (fun _ => 1 / (o153732 g : ℝ) ^ 4) fun v => ψ v p) {v : invariant_forms_submodule g} (wed_100 : v ∈ ReductionCompatible g) :
    AnalyticAt ℂ ψ v ∧ ‖ψ v‖ ≤ 1 / (o153732 g : ℝ) ^ 4 ∧ ∀ Δ, ‖fderiv ℂ ψ v Δ‖ ≤ 1 / 2 * ‖Δ‖ :=
  ⟨AnalyticAt.pi fun p => (hs p v wed_100).1, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (hs p v wed_100).2.1,
    fun Δ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => by
      rw [show fderiv ℂ ψ v = _ from fderiv_pi fun p => (hs p v wed_100).1.differentiableAt]
      exact ((hs p v wed_100).2.2 Δ).trans (scaled_neighborhood_bound_le_half wed_100 (norm_nonneg _) (norm_le_pi_norm Δ))⟩

theorem unique_solution_of_add_image (hs : ∀ p, IsTerm (fun _ => 1 / (o153732 g : ℝ) ^ 4) fun v => ψ v p) {t : BoundedCoefficientFamily g → ℝ} {u v : invariant_forms_submodule g} (hu : u ∈ ReductionCompatible g)
    (wed_100 : v ∈ ReductionCompatible g) (h1 : u + ψ u = exists_combined_theta_data t) (h2 : v + ψ v = exists_combined_theta_data t) : u = v := by
  have eight_mul_sq_le_add_three_cube := (genus_bound_estimates g).2.2.2
  have is_compatible_lie_extension : (0 : ℝ) < o153732 g := by linarith
  have e0 : 0 < 1 / (o153732 g : ℝ) ^ 4 := by positivity
  have e1 : 1 / (o153732 g : ℝ) ^ 3 = o153732 g * (1 / (o153732 g : ℝ) ^ 4) := by field_simp
  obtain ⟨τ, hτ⟩ := exi_104 (R := ReductionCompatible g) (ψ := ψ) (ρ := 1 / (o153732 g : ℝ) ^ 3) (by positivity) fun v wed_100 =>
    ⟨(analytic_contraction_bounds hs wed_100).1, (analytic_contraction_bounds hs wed_100).2.1.trans (by rw [e1]; nlinarith), (analytic_contraction_bounds hs wed_100).2.2⟩
  have k := (hτ (exists_combined_theta_data t) fun v wed_100 => (exists_reduced_jet_bound wed_100).1).2.2.2
  exact (k u hu h1).symm.trans (k v wed_100 h2)

theorem exists_preimage_under_symmetrization (hs : ∀ p, IsTerm (fun _ => 1 / (o153732 g : ℝ) ^ 4) fun v => ψ v p)
    (monomial_parameter_count_condition : ∀ t, T t ∈ ReductionCompatible g ∧ T t + ψ (T t) = exists_combined_theta_data t) {p : WittCoordinateLift g} (hp : witt_lift_condition p) : ∃ t, sym (T t) = p := by
  obtain ⟨-, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩ := genus_bound_estimates g
  have is_compatible_lie_extension : (0 : ℝ) < o153732 g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have symmetric_shear_conjugation : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ o153732 g := by nlinarith
  have e0 : 0 < 1 / (o153732 g : ℝ) ^ 4 := by positivity
  have e2 : (o153732 g : ℝ) ^ 2 * ((o153732 g : ℝ) ^ 2 * (1 / (o153732 g : ℝ) ^ 4)) = 1 := by field_simp
  obtain ⟨s1, s2, ν, d, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩ := hp
  have sp : sym (scalar_tower_polynomial_comparison p) = p := Matrix.ext fun i j => (le_total i j).elim (fun h => norm_sym_entry_le _ h) fun h =>
    (sym_comm _ i j).trans ((norm_sym_entry_le _ h).trans (s1.apply i j))
  have u : EquivariantThetaMap ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have frame_residual : ∀ i j, analytic_jet_coordinates (scalar_tower_polynomial_comparison p) i j = matrix_mul_vec_eq_twice_component ν d i j := fun i j => by
    rw [analytic_jet_coordinates, sp, ← transpose_mul_diagonal_mul_apply, ← a7]; rfl
  have analytic_at_of_local_condition := theta_entry_eq_scaled u le_one_sub_inv_mul fun i j _ => frame_residual i j
  obtain ⟨t0, evr_100, blm_100, def_100⟩ := triangular_coordinate_bound (Y := analytic_jet_coordinates (scalar_tower_polynomial_comparison p)) (η := 0) (fun q => (scalar_tower_polynomial_comparison p q).re)
    (fun q => (s2 _ _).trans_lt (by norm_num)) a1 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack (fun i => by linarith [le_one_sub_inv_mul i]) fun i j h => by simp [analytic_at_of_local_condition i j h]
  have e := normalized_frame_valuation_bound evr_100 def_100
  have coordinate_function_1 : scalar_tower_polynomial_comparison p ∈ ReductionCompatible g := (exists_reduced_jet_bound (t := t0) (by rw [e]; exact mem_closedBall_self (by positivity))).1
  have cont_diff_at_smul_fderiv_apply := (analytic_contraction_bounds hs coordinate_function_1).2.1
  have nb : scalar_tower_polynomial_comparison p + ψ (scalar_tower_polynomial_comparison p) ∈ closedBall (exists_combined_theta_data t0) (1 / (o153732 g : ℝ) ^ 4) := by
    rw [e, mem_closedBall, dist_self_add_left]; exact cont_diff_at_smul_fderiv_apply
  have dl : ∀ i, 16 * (o153732 g * (1 / (o153732 g : ℝ) ^ 4)) ≤ d i := fun i => by
    have := (exists_uniform_section_bound t0).one i
    simp only [blm_100, analytic_at_of_local_condition i i le_rfl, a1, mul_one] at this
    refine le_of_mul_le_mul_left ?_ is_compatible_lie_extension
    have k : 0 < (o153732 g : ℝ) ^ 2 * (1 / (o153732 g : ℝ) ^ 4) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right cN (le_one_sub_inv_mul i).le, mul_le_mul_of_nonneg_right (show 4 ≤ (o153732 g : ℝ) ^ 2 by nlinarith) k.le]
  have η := mul_le_mul_of_nonneg_right power_growth_estimate_of_le_pow e0.le
  obtain ⟨t, c1, -, curve_point_vanishing_of_fiber_hypotheses⟩ := triangular_coordinate_bound (Y := analytic_jet_coordinates (scalar_tower_polynomial_comparison p + ψ (scalar_tower_polynomial_comparison p))) (fun q => ((scalar_tower_polynomial_comparison p + ψ (scalar_tower_polynomial_comparison p)) q).re) (fun q => by
      have shifted_commutator_sandwich_eq_zero := (abs_re_le_norm _).trans ((norm_le_pi_norm _ q).trans cont_diff_at_smul_fderiv_apply)
      have mul_106 : 1 / (o153732 g : ℝ) ^ 4 < 1 / 4 := one_div_lt_one_div_of_lt four_pos
        (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
      rw [Pi.add_apply, add_re]
      exact (abs_add_le _ _).trans_lt (by linarith [show |(scalar_tower_polynomial_comparison p q).re| ≤ 3 / 4 from s2 _ _])) a1 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack dl
    fun i j h => (upper_triangular_error_bound u dl (by positivity) e0.le (fun i j h => by rw [← frame_residual, ← def_100 i j h]; exact jet_remainder_le nb i j)
      (η.trans (by linarith [mul_pos is_compatible_lie_extension e0])) i j h).trans η
  exact ⟨t, (congrArg sym (unique_solution_of_add_image hs (monomial_parameter_count_condition t).1 coordinate_function_1 (monomial_parameter_count_condition t).2 (normalized_frame_valuation_bound c1 curve_point_vanishing_of_fiber_hypotheses).symm)).trans sp⟩

theorem fderiv_injective (hs : ∀ p, IsTerm (fun _ => 1 / (o153732 g : ℝ) ^ 4) fun v => ψ v p) (Adj_100 : ContDiff ℝ ω T)
    (monomial_parameter_count_condition : ∀ t, T t ∈ ReductionCompatible g ∧ T t + ψ (T t) = exists_combined_theta_data t) (t : BoundedCoefficientFamily g → ℝ) : Function.Injective (fderiv ℝ T t) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ h => eq_zero_of_vanishing_directional_derivatives (t := t) fun p => ?_
  have d := Adj_100.differentiable (by simp) t
  have c := fderiv_complex_comp_real (analytic_contraction_bounds hs (monomial_parameter_count_condition t).1).1.differentiableAt d ξ
  have k := (d.hasFDerivAt.fun_add c.1.hasFDerivAt).hasLineDerivAt ξ
  rw [ContinuousLinearMap.add_apply, c.2, h, map_zero, add_zero, funext fun t => (monomial_parameter_count_condition t).2] at k
  exact hasDerivAt_pi.1 k p

theorem stable_field_bound {δ : right_index_finset g → invariant_forms_submodule g → invariant_forms_submodule g} (hs : ∀ p, IsTerm (fun _ => 1 / (o153732 g : ℝ) ^ 4) fun v => ψ v p)
    (hd : ∀ k, ∀ v ∈ ReductionCompatible g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1) :
    ∃ T : (BoundedCoefficientFamily g → ℝ) → invariant_forms_submodule g, ContDiff ℝ ω T ∧ (∀ t, T t ∈ ReductionCompatible g ∧ T t + ψ (T t) = exists_combined_theta_data t) ∧
      (∀ p, witt_lift_condition p → ∃ t, sym (T t) = p) ∧ (∀ t, Function.Injective (fderiv ℝ T t)) ∧
      (∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => exists_combined_theta_data t k) t ξ • δ k (T t)) ∧
      ∀ t ξ Λ, 0 ≤ Λ → (∀ p, |fderiv ℝ (indexed_univariate_polynomial p) t ξ| ≤ Λ) → (∀ i j, |fderiv ℝ (exists_fixed_tripotent_of_idempotent i j) t ξ| ≤ Λ) →
        (∀ k : Fin g, |fderiv ℝ (eval_product_coeff_relation (k + 1)) t ξ| ≤ Λ) → nhds_within_eq_of_generation_bounds (T t) (fderiv ℝ T t ξ) ≤ (o153732 g : ℝ) ^ 7 * Λ :=
  let ⟨T, Adj_100, monomial_parameter_count_condition, _, converges_adically, automorphy_factor_submodule⟩ := exists_column_choice_for_det_product hs hd
  ⟨T, Adj_100, monomial_parameter_count_condition, fun _ => exists_preimage_under_symmetrization hs monomial_parameter_count_condition, fderiv_injective hs Adj_100 monomial_parameter_count_condition, converges_adically, automorphy_factor_submodule⟩

end PolynomialMatrix_4.AnalyticDegreeBounds
