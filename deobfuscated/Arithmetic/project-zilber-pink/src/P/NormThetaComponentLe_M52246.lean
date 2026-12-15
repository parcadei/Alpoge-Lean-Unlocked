import P.AutomorphyFactorNormBounds_M28615

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.matrix_index_family_2
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix Complex Metric K Function
open analytic_on_complex_ball (sum_100 local_parameter)
open H (aeval_preserves_congruence)
variable {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (matrix_lattice_of_coprime_level : analytic_on_complex_ball.finite_family_type) (g : GradedFractionGenerators F)

theorem norm_theta_component_le {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {i} (h : {i} ∈ C.𝒯 3) (y) : ‖C.θ 3 y i‖ ≤ exists_valuation_witnesses C y * ‖C.θ 3 y‖ := by
  have := Finset.single_le_sum (f := fun T => ∏ i ∈ T, ‖C.θ 3 y i‖ / ‖C.θ 3 y‖) (fun T _ => by positivity) h
  rw [Finset.prod_singleton] at this
  rcases (norm_nonneg (C.θ 3 y)).eq_or_lt with e | e
  · exact (norm_le_pi_norm _ i).trans_eq (by rw [← e, mul_zero])
  · exact (div_le_iff₀ e).1 this
include weighted_projectors_mul_inverse cn matrix_lattice_of_coprime_level g

theorem up (eval_eq_zero_of_aeval_eq_zero_of_indep : analytic_on_complex_ball.algebraic_specialization_condition_1) (p1 : Z.number_field_valuation_bound) (nm : ExplicitInequalities_1 F S) (eventually_one_le_weighted_norm_sq : matrix_norm_bound_1 F) (cN : analytic_matrix_data F) (nu : nilpotent_period_map_det_norm_criterion F S) : SubobjectUltraproduct (mem_succ_of_bounded_iteration F) S := fun D R b s l y hy => by
  obtain ⟨γ, i, a, coeff_add_2, q⟩ := eventually_one_le_weighted_norm_sq.at g s 0 1 (by omega) y hy
  have n := cN.at g s 1 2 (by omega) a coeff_add_2
  obtain ⟨r1, ⟨k, shifted_commutator_sandwich_eq_zero, -, com_109, exists_valuation_comparison_family, -⟩, one, -⟩ := nm.nm D 3 R s ⟨three_pos, dvd_rfl, o153732 g s 0⟩
  have u : analytic_projection_condition (F^[2] R) (S.C D) := nu.at g s 0 2
  generalize S.C D = C at *
  have hb := (C.base 3 three_pos dvd_rfl).1
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g s.1) k 1 := ⟨shifted_commutator_sandwich_eq_zero⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g s.1) (C.r 3) 1 := ⟨r1⟩
  refine ⟨γ, i, a, bounded_projection_data_mono coeff_add_2 (iterate_le_of_le_ninety_nine g l), q, (Z.PolynomialDifferentials_2.theta_height_invariant hb hy i).ge.trans ?_⟩
  generalize arithmeticAction_1 γ y = y at q ⊢
  obtain ⟨t, t0, x, hx, tr⟩ := q
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨E, hE⟩ := p1 D _ _ _ k hb exists_valuation_comparison_family 1
  have mixed_anticommutator_eq_scaled_delta := (n.ht x hx t t0 _ tr).1
  have p := @annihilator_bound_pos (F^[2] R) _ _ y
  have key : ∀ T ∈ C.𝒯 3, ∏ i ∈ T, ‖C.θ 3 y i‖ / ‖C.θ 3 y‖ ≤ (F^[12] R : ℕ) * Real.exp (-‖t‖) * exi_101 (F^[7] R) t := fun T hT => by
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (one T hT)
    obtain ⟨Θ, d, norm_sq_mul_pow_le_sum_of_squares, e⟩ := tripotent_period_estimate weighted_projectors_mul_inverse cn matrix_lattice_of_coprime_level n (o153732 g s 2) (o153732 g s 6) hx (exists_valuation_comparison_family i) fun y v =>
      (norm_le_pi_norm _ i).trans ((u y v.1).1.trans (valuation_entry_le_factor_mul_norm_sq v.2 (o153732 g s 9)))
    have w : ((F^[9] R : ℕ) : ℝ) * (F^[6] R : ℕ) ^ k ≤ (F^[12] R : ℕ) := by exact_mod_cast o153732 g s 12
    have z := eval_eq_zero_of_aeval_eq_zero_of_indep D k _ com_109 (show analytic_on_complex_ball.has_normalized_inverse_data D k (C.θ 3 · i) from ⟨E ^ 2, fun y v => by
      obtain ⟨γ, -, a⟩ := hE y v
      have a1 := pow_le_pow_left₀ (norm_nonneg _) (norm_theta_component_le hT y) 2
      have a0 : 0 ≤ sum_100 D y := norm_nonneg _
      have a2 := pow_nonneg a0 k
      have a3 : 0 ≤ exists_valuation_witnesses C y := Finset.sum_nonneg fun _ _ => by positivity
      have le_one_sub_inv_mul : 0 ≤ ‖C.θ 3 y‖ ^ 2 * sum_100 D y ^ k := by positivity
      refine (mul_le_mul_of_nonneg_right a1 a2).trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) a 2))
      rw [mul_pow, mul_assoc, mul_pow, pow_one]
      have iterate_two_pow_le_ack := le_mul_of_one_le_left (add_nonneg zero_le_one le_one_sub_inv_mul) (le_add_of_nonneg_right (norm_nonneg (arithmeticAction_1 γ y)) : (1 : ℝ) ≤ _)
      exact mul_le_mul_of_nonneg_left (((le_add_of_nonneg_left zero_le_one).trans iterate_two_pow_le_ack).trans
        (le_self_pow₀ ((le_add_of_nonneg_right le_one_sub_inv_mul).trans iterate_two_pow_le_ack) two_ne_zero)) (sq_nonneg _)⟩)
    have m := mem_closed_ball_of_im_nonneg (b := F^[2] R) im
    have r : (1 : ℝ) < 1 + 1 / (F^[2] R : ℕ) := lt_add_of_pos_right _ (one_div_pos.2 (Nat.cast_pos.2 (o153732 g s 2 : 1 ≤ _)))
    have A := le_exp_of_pointwise_decay t0 ((norm_sq_mul_pow_le_sum_of_squares _ m).1.trans w) fun j => by
      have v : ‖integral_matrix_cast_eq (fun j => I * t j) j‖ ≤ Real.exp (-t j) := (norm_exponential_coordinate_1 _ j).trans_le (Real.exp_le_exp.2 (by
        rw [I_mul_im, ofReal_re]; nlinarith [t0 j, Real.pi_gt_three]))
      have z0 := (norm_sq_mul_pow_le_sum_of_squares _ (DirectSumDecomposition.valuation_of_transcendence_basis m j (mem_closedBall_self (zero_le_one.trans r.le)))).2 z ⟨j, update_self ..⟩
      have := dist_le_div_mul_dist_of_mapsTo_ball ((DirectSumDecomposition.exists_homogeneous_block_restriction d m j).mono ball_subset_closedBall) (R₂ := (F^[12] R : ℕ)) (fun w' v' => by
        beta_reduce; rw [z0, mem_closedBall_zero_iff]; exact (norm_sq_mul_pow_le_sum_of_squares _ (DirectSumDecomposition.valuation_of_transcendence_basis m j (ball_subset_closedBall v'))).1.trans w)
        (mem_ball_zero_iff.2 ((v.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (t0 j)))).trans_lt r))
      beta_reduce at this
      rw [z0, update_eq_self, dist_zero_right, dist_zero_right] at this
      exact this.trans (mul_le_mul (div_le_self (Nat.cast_nonneg _) r.le) v (norm_nonneg _) (Nat.cast_nonneg _))
    have B := (pow_le_pow_left₀ (norm_nonneg _) ((automorphy_factor_norm_bounds n hx im).1.trans (annihilator_bound_antitone (norm_imaginary_vector_le t))) k).trans (annihilator_pow_le (o153732 g s 4))
    rw [Finset.prod_singleton, div_eq_mul_inv, e _ _ im tr, mul_assoc]
    exact mul_le_mul A ((mul_le_mul B (((one_div _).ge.trans (div_le_of_le_mul₀ (norm_nonneg _) p.le (u y tr.1).2)).trans
      (annihilator_bound_mono_1 (mixed_anticommutator_eq_scaled_delta.trans (mul_one_add_norm_le_annihilator_bound (o153732 g s 2))) (o153732 g s 6))) (by positivity) annihilator_bound_pos.le).trans (sum_compl_map_mul (o153732 g s 7))) (by positivity) (by positivity)
  have c : (C.𝒯 3).card ≤ 2 ^ C.r 3 := (Finset.card_le_univ _).trans_eq (by simp)
  have evr_100 : ((2 * F^[2] R : ℕ) : ℝ) ≤ b := Nat.cast_le.2 ((o153732 g s 3).trans (iterate_le_of_le_ninety_nine g l))
  have exi_122 : (0 : ℝ) < b := Nat.cast_pos.2 ((o153732 g s 0 : 1 ≤ _).trans (iterate_le_of_le_ninety_nine g l))
  have v : ‖y‖ / b ≤ (1 + ‖t‖) / 2 := by
    rw [div_le_iff₀ exi_122]
    push_cast at evr_100
    nlinarith [norm_nonneg t]
  calc _ ≤ _ := Finset.sum_le_card_nsmul _ _ _ key
    _ ≤ (2 ^ C.r 3 : ℕ) * ((F^[12] R : ℕ) * Real.exp (-‖t‖) * (((2 * F^[7] R * F^[7] R) ^ F^[7] R : ℕ) * Real.exp ((1 + ‖t‖) / 2))) := by
      have := @annihilator_bound_pos (F^[7] R) _ _ t
      rw [nsmul_eq_mul]
      exact mul_le_mul (Nat.cast_le.2 c) (mul_le_mul_of_nonneg_left (annihilator_bound_le_pow_mul_exp (o153732 g s 7)) (by positivity)) (by positivity) (by positivity)
    _ = (2 ^ C.r 3 * F^[12] R * (2 * F^[7] R * F^[7] R) ^ F^[7] R : ℕ) * Real.exp 1 * Real.exp (-((1 + ‖t‖) / 2)) := by
      rw [mul_assoc _ (Real.exp 1), ← Real.exp_add, show 1 + -((1 + ‖t‖) / 2) = -‖t‖ + (1 + ‖t‖) / 2 by ring, Real.exp_add,
        Nat.cast_mul, Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul ((mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (Nat.cast_nonneg _)).trans
      (by norm_cast; exact (o153732 g s 15).trans (iterate_le_of_le_ninety_nine g l))) (Real.exp_le_exp.2 (neg_le_neg v)) (by positivity) exi_122.le

end PolynomialMethods.multivariate_polynomial_condition_29.matrix_index_family_2
