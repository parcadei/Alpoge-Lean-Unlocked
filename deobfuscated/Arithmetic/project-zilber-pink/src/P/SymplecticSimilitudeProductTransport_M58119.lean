import P.AutomorphyFactorNormBounds_M28615

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.matrix_index_family_2
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix Complex Metric K Function
open analytic_on_complex_ball (sum_100 local_parameter)
open H (aeval_preserves_congruence)
variable {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (matrix_lattice_of_coprime_level : analytic_on_complex_ball.finite_family_type) (g : GradedFractionGenerators F)

include weighted_projectors_mul_inverse cn matrix_lattice_of_coprime_level g

theorem symplectic_similitude_product_transport (cN : analytic_matrix_data F) : square_corner_polynomial_hypothesis (mem_succ_of_bounded_iteration F) := fun D R b s l k shifted_commutator_sandwich_eq_zero f σ a coeff_add_2 h m x hx hs t t0 y tr => by
  have n := cN.at g s 0 1 (by omega) a coeff_add_2
  have X := a.exists_finite_valuation_cover_2.2 hx
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g s.1) k 0 := ⟨shifted_commutator_sandwich_eq_zero⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g s.1) (Finset.univ : Finset (Fin a.m)).card 0 := ⟨(a.ind.fintype_card_le_finrank.trans_eq (by simp)).trans s.2.1.1⟩
  have h_loc_2974 : 0 ≤ σ := (mul_nonneg_iff_of_pos_right annihilator_bound_pos).1 ((norm_nonneg _).trans (m x X))
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨Θ, d, norm_sq_mul_pow_le_sum_of_squares, e⟩ := tripotent_period_estimate weighted_projectors_mul_inverse cn matrix_lattice_of_coprime_level n (o153732 g s 1) (o153732 g s 4) hx h fun y v =>
    (m y v.1).trans (mul_le_mul_of_nonneg_left (valuation_entry_le_factor_mul_norm_sq v.2 (o153732 g s 8)) h_loc_2974)
  have w : ((F^[8] R : ℕ) : ℝ) * (F^[4] R : ℕ) ^ k ≤ (F^[9] R : ℕ) := by exact_mod_cast o153732 g s 9
  have e0 := e 0 x (fun _ => le_rfl) ⟨X, by simp [IsHypersurfacePresentation.e2, IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1, ad]⟩
  rw [show integral_matrix_cast_eq (0 : Fin a.m → ℂ) = 1 from funext fun j => by simp [integral_matrix_cast_eq, SiegelGeometry.ex]] at e0
  have eventually_eq_of_equal_invariants := (automorphy_factor_norm_bounds n hx (z := 0) fun _ => le_rfl).1.trans (valuation_entry_le_factor_mul_norm_sq (a := 0) (by simp) (o153732 g s 4))
  obtain ⟨p, p1, -, projection_eq_of_bracket_eq_zero⟩ := DirectSumDecomposition.holomorphic_closed_ball_estimate (integral_matrix_cast_eq fun j => I * t j) (Real.exp_pos (-(2 * ‖t‖))) (Real.exp_le_one_iff.2 (by simp)) (fun j => by
      rw [norm_exponential_coordinate_1, I_mul_im, ofReal_re, Real.exp_le_exp, Real.exp_le_one_iff]
      constructor <;> nlinarith [t0 j, Real.pi_pos, Real.pi_le_four, (le_abs_self _).trans (norm_le_pi_norm t j)])
    Finset.univ (F^[12] R) Θ (σ * (F^[9] R : ℕ)) (o153732 g s 12) (add_le_add le_rfl (one_div_le_one_div_of_le
      (Nat.cast_pos.2 (o153732 g s 1 : 1 ≤ _)) (Nat.cast_le.2 (o153732 g s 12)))) d
    (fun q v => (norm_sq_mul_pow_le_sum_of_squares q v).1.trans ((mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left w h_loc_2974))) (by
      calc _ ≤ R * (‖Θ 1‖ * (F^[4] R : ℕ) ^ k) * (F^[9] R : ℕ) := by
            gcongr
            exact hs.trans (by rw [e0]; gcongr)
        _ = (R * F^[4] R ^ k * F^[9] R : ℕ) * ‖Θ 1‖ := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (o153732 g s 12)) (norm_nonneg _))
  have extend_with_witnesses : F^[12] R ^ 12 ^ (Finset.univ : Finset (Fin a.m)).card ≤ F^[13] R := o153732 g s 13
  generalize F^[12] R ^ 12 ^ (Finset.univ : Finset (Fin a.m)).card = G at p1 projection_eq_of_bracket_eq_zero extend_with_witnesses
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g s.1) G 13 := ⟨extend_with_witnesses⟩
  choose u v u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero using fun j => p1 j (Finset.mem_univ j)
  have valuation_normalization_condition : 6 * G ≤ F^[14] R := o153732 g s 14
  obtain ⟨α, hα, sh⟩ := (cN.at g s 14 15 (by omega) a (bounded_projection_data_mono coeff_add_2 (o153732 g s 14))).sh (fun j => ((6 * u j : ℕ) : ℚ) / v j) fun j =>
    dependent_of_bounded_rational (by have := u1 j; omega) (by have := u1 j; have := mem_subfield_of_algebraic_sequence j; omega) (by have := mem_subfield_of_algebraic_sequence j; omega)
  replace sh := sh _ x y tr
  obtain ⟨z, specialize_integer_variables⟩ : ∃ z : Fin a.m → ℂ, z = fun j => I * t j + ((((6 * u j : ℕ) : ℚ) / v j : ℚ) : ℂ) := ⟨_, rfl⟩
  rw [← specialize_integer_variables] at sh
  have sum_imaginary_smul_eq : ∀ j, 0 ≤ (z j).im := fun j => by rw [specialize_integer_variables, add_im, ratCast_im, add_zero]; exact im j
  have f670928 : integral_matrix_cast_eq z = p := funext fun j => by
    rw [triple_sub_one_mul_eq_zero, integral_matrix_cast_eq, integral_matrix_cast_eq, SiegelGeometry.ex, SiegelGeometry.ex, DirectSumDecomposition.dou_100, ← exp_nat_mul, ← exp_add, specialize_integer_variables]
    congr 1
    push_cast
    ring
  have t1 := (n.ht x hx t t0 y tr).2
  have frame_residual := norm_nonneg y
  have matrix_transform_complexity : ‖z‖ ≤ exi_101 (F^[1] R + 6) y := le_trans ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
    have a1 : ((6 * u j : ℕ) : ℝ) / v j ≤ 6 := div_le_of_le_mul₀ (by positivity) (by positivity) (by have := u1 j; norm_cast; omega)
    rw [specialize_integer_variables]
    refine (norm_add_le _ _).trans ?_
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, norm_div, Complex.norm_natCast, Complex.norm_natCast, Nat.cast_add, Nat.cast_ofNat]
    linarith [(norm_le_pi_norm (fun j => I * t j) j).trans (norm_imaginary_vector_le t)]) (mul_one_add_norm_le_annihilator_bound (by omega))
  have B := ackermann_iterate_bound (k := k) ((automorphy_factor_norm_bounds n hx sum_imaginary_smul_eq).2.trans (mul_le_mul_of_nonneg_right (annihilator_bound_mono_1 matrix_transform_complexity (o153732 g s 6)) (norm_nonneg _))) (norm_nonneg (Θ (integral_matrix_cast_eq z)))
  rw [← e z _ sum_imaginary_smul_eq sh, f670928] at B
  have c : ((F^[15] R * F^[15] R + G * (2 * F^[1] R) : ℕ) : ℝ) ≤ b := Nat.cast_le.2 ((o153732 g s 17).trans (iterate_le_of_le_ninety_nine g l))
  refine ⟨α, tangent_size_mono hα (iterate_le_of_le_ninety_nine g l), le_of_mul_le_mul_right ?_ (Real.exp_pos ((F^[15] R : ℕ) * (F^[15] R : ℕ) * (1 + ‖y‖)))⟩
  calc _ ≤ σ * (F^[9] R : ℕ) * Real.exp (-(2 * ‖t‖)) ^ G := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
        refine mul_le_mul (le_mul_of_one_le_right h_loc_2974 (Nat.one_le_cast.2 (o153732 g s 9))) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
        push_cast at c
        nlinarith [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 1 + ‖y‖), mul_le_mul_of_nonneg_left t1 G.cast_nonneg]
    _ ≤ G * (‖f (aeval_preserves_congruence D α y)‖ * exi_101 (F^[6] R) y ^ k) := projection_eq_of_bracket_eq_zero.trans (mul_le_mul_of_nonneg_left B G.cast_nonneg)
    _ ≤ _ := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul ((Nat.cast_le.2 extend_with_witnesses).trans (le_annihilator_bound (o153732 g s 13))) (annihilator_pow_le (o153732 g s 8))
          (pow_nonneg annihilator_bound_pos.le k) annihilator_bound_pos.le).trans ((sum_compl_map_mul (o153732 g s 15)).trans annihilator_bound_le_exp)) (norm_nonneg _)

end PolynomialMethods.multivariate_polynomial_condition_29.matrix_index_family_2
