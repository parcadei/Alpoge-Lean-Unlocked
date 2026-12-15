import P.AutomorphyFactorNormBounds_M28615

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.matrix_index_family_2
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix Complex Metric K Function
open analytic_on_complex_ball (sum_100 local_parameter)
open H (aeval_preserves_congruence)
variable {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (matrix_lattice_of_coprime_level : analytic_on_complex_ball.finite_family_type) (g : GradedFractionGenerators F)

include weighted_projectors_mul_inverse cn matrix_lattice_of_coprime_level g

theorem scaled_span_pow_mul_mem (eventually_one_le_weighted_norm_sq : matrix_norm_bound_1 F) (cN : analytic_matrix_data F) (co : smooth_continuity_condition_2 F) : analytic_field_condition (mem_succ_of_bounded_iteration F) := fun D R b s l k f σ h m y hy => by
  obtain ⟨γ, i, a, coeff_add_2, q⟩ := eventually_one_le_weighted_norm_sq.at g s 0 1 (by omega) y hy
  have n := cN.at g s 1 2 (by omega) a coeff_add_2
  have u := holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level i
  have mixed_anticommutator_eq_scaled_delta := (n.sys y hy γ u q).trans (mul_one_add_norm_le_annihilator_bound (o153732 g s 2))
  obtain ⟨t, t0, x, hx, tr⟩ := q
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨Θ, -, norm_sq_mul_pow_le_sum_of_squares, e⟩ := tripotent_period_estimate weighted_projectors_mul_inverse cn matrix_lattice_of_coprime_level n (o153732 g s 2) (o153732 g s 6) hx h fun y u => m y (weierstrass_bound_mono (iterate_le_of_le_ninety_nine g l) u)
  have derivation_coordinate_eq_sum := (automorphy_factor_norm_bounds n hx im).1.trans (annihilator_bound_mono_1 ((norm_imaginary_vector_le t).trans (((n.ht x hx t t0 _ tr).2.trans (mul_one_add_norm_le_annihilator_bound (o153732 g s 2))).trans
    (annihilator_bound_mono_1 mixed_anticommutator_eq_scaled_delta (o153732 g s 6)))) (o153732 g s 10))
  replace norm_sq_mul_pow_le_sum_of_squares := (norm_sq_mul_pow_le_sum_of_squares _ (mem_closed_ball_of_im_nonneg im)).1
  replace e := e _ _ im tr
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  have deriv_eq_sub_base_value : sum_100 D y ≤ ‖D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y‖ := (abs_le_of_sq_le_sq' (by
    nlinarith [sq_nonneg ‖D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y‖, (c0 y hy).1, (c0 y hy).2.1, (c0 _ tr.1).2.1, (analytic_on_complex_ball.P.valuation_subring_coordinate_criterion cn u hy).2.2]) (norm_nonneg _)).2
  have c1 : (1 : ℝ) ≤ (F^[6] R : ℕ) := Nat.one_le_cast.2 (o153732 g s 6)
  have h_loc_2974 : 0 ≤ σ := (mul_nonneg_iff_of_pos_right (by positivity)).1 ((norm_nonneg _).trans norm_sq_mul_pow_le_sum_of_squares)
  have p := @annihilator_bound_pos (F^[2] R) _ _ y
  have p' := @annihilator_bound_pos (F^[10] R) _ _ y
  rw [h.2 γ i y hy, norm_mul, norm_pow, mul_comm] at e
  calc _ ≤ _ := ackermann_iterate_bound (k := k) (((co.at g s 0 2).1 y hy).2.1.trans (mul_le_mul_of_nonneg_left deriv_eq_sub_base_value p.le)) (norm_nonneg (f y))
    _ ≤ σ * (F^[6] R : ℕ) ^ k * exi_101 (F^[10] R) y ^ k * exi_101 (F^[2] R) y ^ k := by rw [local_parameter, e]; gcongr
    _ = σ * ((F^[6] R : ℕ) * exi_101 (F^[10] R) y * exi_101 (F^[2] R) y) ^ k := by ring
    _ ≤ σ * exi_101 b y ^ k := by
      gcongr
      exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_annihilator_bound (o153732 g s 6)) p'.le).trans (sum_compl_map_mul (o153732 g s 11))) p.le).trans
        (sum_compl_map_mul ((o153732 g s 12).trans (iterate_le_of_le_ninety_nine g l)))
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_aeval_annihilator_bound k.le_succ) h_loc_2974

end PolynomialMethods.multivariate_polynomial_condition_29.matrix_index_family_2
