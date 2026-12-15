import P.UniformPointsOfDehomogenization_M98183
import P.GaloisStableRationalFamily_M44887

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.IntegralPolynomial_2
open Matrix Polynomial
open L (SurjectiveParabolicLieEndomorphism)
open multivariate_polynomial_analytic_hypothesis (Ari_100 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
open has_prescribed_valuation_exponents (definable_coordinate_bounds finite_coordinate_estimates)
open PolynomialMethods.IntegralPolynomial_7 (local_number_field_estimate coordinate_subspace)
theorem prime_bound_of_polynomial_condition (analytic_polynomial_of_matrix_bounds : E.graded_fraction_analytic_polynomial_bound) (aut : has_prescribed_valuation_exponents.field_extension_polynomial_condition) : PolynomialMethods.IntegralPolynomial_7.local_comparison_at_prime_power := fun D C p hp e h3 integer_ring_criterion_of_saturation c2 curve_point_vanishing_of_fiber_hypotheses r₀ c₁ c' not_countable_image_ball lie_102 red split_frame_polynomial_bound tendsto_inv_pow_at_top_zero hc
    P b γ u E f x W 𝔱 δ₀ δ bs mk root_system_element transcendence_basis_specialization_step => by
  replace split_frame_polynomial_bound := split_frame_polynomial_bound.2
  have cont_diff_at_smul_fderiv_apply := rational_projector_uniform_bound D.n (local_number_field_estimate D.n) (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  generalize coordinate_subspace D.n (local_number_field_estimate D.n) = curve_point_bound_of_auxiliary_bounds at cont_diff_at_smul_fderiv_apply hc
  obtain ⟨pair_eq_code_of_equality, -, hδ, h_arg_6730, ⟨N, -, h_loc_9805⟩, ⟨-, -, A, -, dA, -⟩, h_loc_13021, fr⟩ := transcendence_basis_specialization_step.frob
  have exi_119 : ∀ M, 0 < M → M.Coprime p → Ari_100 p (3 * M) := fun M a b => ⟨by omega, dvd_mul_right _ _, (K.curve_point_vanishing_of_fiber_hypotheses h3).mul_left b⟩
  obtain ⟨w, lw⟩ := K.uniform_bound_of_projective_generators hp.out (fun M => skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le (W (3 * M)).1)) fun M M' a b c => local_conjugacy_of_period_lattice hp.out fun i j => (Int.natCast_dvd_natCast.2
    (dvd_mul_left M 3)).trans ((transcendence_basis_specialization_step.cyclotomic_exponents_compatible _ (exi_119 M (Nat.pos_of_dvd_of_pos c a) (b.coprime_dvd_left c))).2 _ (exi_119 M' a b) (mul_dvd_mul_left 3 c) i j)
  have wK := K.mem_third_level_of_subspace_divisor h3 fun M a b => ⟨_, (transcendence_basis_specialization_step.cyclotomic_exponents_compatible _ (exi_119 M a b)).1, lw M a b⟩
  replace lw : ∀ M, Ari_100 p M → matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le (W M).1)) w := fun M l => valuation_condition_iff_cartier_1.2 fun q =>
    (valuation_condition_iff_cartier_1.1 (local_conjugacy_of_period_lattice hp.out ((transcendence_basis_specialization_step.cyclotomic_exponents_compatible M l).2 _ (exi_119 M l.1 l.2.2) (dvd_mul_left _ _))) q).trans (valuation_condition_iff_cartier_1.1 (lw M l.1 l.2.2) q)
  obtain ⟨⟨w, rfl⟩, localize_at_element⟩ := (split_frame_polynomial_bound _ wK.1).1
  obtain ⟨γ, rfl⟩ := (split_frame_polynomial_bound _ bs.2.2.2.1.1).1.1
  have iterated_directional_deriv := trace_dual_frame_of_level wK
  have curve_point_vanishing_of_fiber_hypotheses : has_prescribed_valuation_exponents.CartierOperator 3 δ 1 := by
    obtain ⟨d, B, a, k⟩ := transcendence_basis_specialization_step.one 0
    obtain ⟨-, -, tez_100, twm_100, -⟩ := C.wf _ _ _ _ mk
    simp only [zero_add, pow_one] at k
    choose Z int_109 using fun i j => dvd_sub (tez_100 i j) (twm_100 3 _ (by omega) (dvd_mul_right 3 r₀) i j)
    generalize u (3 * r₀) = v at *
    generalize W (3 * r₀) = V at *
    have z : v - 1 = (3 : ℤ) • of Z := Matrix.ext fun i j => (by simp : _ = _).trans (int_109 i j)
    refine ⟨d, V⁻¹.1 * ((r₀ : ℤ) • B + (d : ℤ) • ((∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1)), a.coprime_mul_right_right, ?_⟩
    rw [eq_add_of_sub_eq (geom_sum_mul v c₁).symm, z, mul_smul_comm, add_mul, one_mul, smul_mul_assoc] at k
    generalize (∑ i ∈ Finset.range c₁, v ^ i) * of Z * V.1 = Y at k
    rw [coordinate_map_mul_vec, ← mul_smul_comm]
    refine ((exists_bounded_conjugate_cocharacter (Int.castRingHom ℚ) V).inv_mul_cancel_left _).symm.trans (congrArg (pairing_condition_of_abs_det_le V⁻¹.1 * ·) (show pairing_condition_of_abs_det_le V.1 * _ = _ from ?_))
    rw [mul_smul_comm, mul_sub, mul_one]
    generalize pairing_condition_of_abs_det_le V.1 * δ = T at k
    ext i j
    have := congrFun₂ k i j
    simp only [pairing_condition_of_abs_det_le, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at this ⊢
    push_cast at this ⊢
    linear_combination this
  obtain ⟨-, s, n1, mp⟩ := aut D x transcendence_basis_specialization_step.tor.1.1 δ hδ.1 h_loc_9805.2.1 (fixes_residue_of_fixes_generators transcendence_basis_specialization_step.tor.1.2.2 h_arg_6730)
  have fr : w.1 * skew_adjoint_of_hermitian_contraction p δ ^ f = γ.1 ^ (c₁ * f) * w.1 := eq_of_all_level_congruences hp.out h3 fun M l => valuation_condition_iff_cartier_1.2 fun q => by
    have i := cartier_operator_of_scaled_relation (q := q) (N := 1) (fun k => q.2 ((Nat.prime_dvd_prime_iff_eq q.1.2 hp.out).1 (q.1.2.dvd_of_dvd_pow k)))
      ⟨A, by rwa [Nat.cast_one, one_smul]⟩
    have k := valuation_condition_iff_cartier_1.1 (matrix_congruent_of_equiv hp.out (fr M l)) q
    rw [local_matrix_map_mul, coordinate_map_mul_vec, local_matrix_map_mul, matrix_embedding_pow, padic_map_pow, padic_map_pow] at k
    rw [Nat.cast_one, one_smul, padic_map_pow] at i
    have a := valuation_condition_iff_cartier_1.1 (lw M l) q
    exact ((a.symm.coeff_mul_sub_extremes_mem (cartier_sub_self (norm_nonneg _)) (norm_nonneg _) (trace_dual_one_iff.1 iterated_directional_deriv q).1 i).trans k).trans (((valuation_condition_iff_cartier_1.1 (root_system_element M l.1 l.2.2) q).cartier_operator_pow_sub_pow
      (norm_nonneg _) (cartier_operator_of_integer_matrix _) root_system_element.int _).coeff_mul_sub_extremes_mem a (norm_nonneg _) ((cartier_operator_of_integer_matrix _).pow _) (trace_dual_one_iff.1 iterated_directional_deriv q).1)
  have cm : ∀ y : (transform_compatible D.n ℚ)ˣ, y.1 ∈ Algebra.adjoin ℚ {δ} → ∀ η, η = 1 ∨ integral_matrix_candidates e γ 1 η → Commute (w⁻¹ * η * w) (le_pow_of_exponent_le p y) := fun y m η c =>
    Units.ext (commute_adjoin_of_commute_pow s curve_point_vanishing_of_fiber_hypotheses pair_eq_code_of_equality (by
      rw [← w.inv_mul_cancel_left (_ ^ f), fr, ← mul_assoc]
      exact Commute.units_val (((c.elim (· ▸ .one_left _) (·.2.1)).pow_right (c₁ * f)).map (MulAut.conj w⁻¹))) m)
  have exists_rational_intertwiner_of_weight_vanishing : (1 : U D.n p).1 ∈ fib_100 D p ∧ CompatibleValuationFamily P (P.exists_congruent_factor (1 : U D.n p).1) ∧ Commute γ 1 := by
    obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
    exact ⟨K.fiber_mem_of_subspace_divisor K.one_add_sqrt_le_two, (witt_lift_one_apply (P := P)).symm ▸ (red.1 P ok).1, .one_right _⟩
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {i j}, i ≤ j → p ^ i ≤ p ^ j := Nat.pow_le_pow_right hp.out.pos
  refine ⟨fun _ => ⟨δ, Algebra.self_mem_adjoin_singleton _ _, Algebra.self_mem_adjoin_singleton _ _, hδ, ?_, p ^ c₁, exists_uniform_valuation_bound_of_is_algebraic (by omega),
    pow_pos hp.out.pos _, Nat.cast_pow (α := ℚ) p c₁ ▸ h_loc_13021⟩, trivial⟩
  have iR : ∀ b ∈ ArithmeticProjectorData δ, ‖b‖ = 1 ∧ IsIntegral ℤ ((p ^ c₁ : ℕ) * b) := fun b m => ⟨n1 b (mem_theta_addition_law_iff.1 m), by
    have := has_prescribed_valuation_exponents.factorial_smul_is_integral (P := (p : ℚ) ^ c₁ • X) (mem_theta_addition_law_iff.1 m) (by rwa [map_smul, aeval_X])
    rwa [map_smul, aeval_X, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast, ← Nat.cast_pow] at this⟩
  obtain ⟨N₁, n0, hN⟩ := has_prescribed_valuation_exponents.den s
  replace cont_diff_at_smul_fderiv_apply := fun Q weighted_value_condition => cont_diff_at_smul_fderiv_apply p _ ((1 * p) ^ integer_ring_criterion_of_saturation) Q δ s curve_point_vanishing_of_fiber_hypotheses (pow_pos hp.out.pos c₁) (by positivity) weighted_value_condition iR fun t y F a l => by
    obtain ⟨i, m768693, j, exists_uniform_theta_exponent, ne, k⟩ := finite_product_modular_divisibility analytic_polynomial_of_matrix_bounds not_countable_image_ball h3 lie_102 wK.1 iterated_directional_deriv (g := w) (N₁ := N₁) ⟨⟨b, bs⟩, exists_rational_intertwiner_of_weight_vanishing, localize_at_element, ((trace_pairing_nondegenerate (α := 1) (ideal_point_of_weighted_pullback (K.weighted_pullback_self n0))).mul iterated_directional_deriv).reindex_bounded_family
      (by rw [map_one, one_mul]), fun q => (trace_dual_one_iff.1 ((iterated_directional_deriv.exi_104.mul (trace_dual_frame_of_level bs.2.2.2.1)).mul iterated_directional_deriv) q).1, (iterated_directional_deriv.exi_104.mul iterated_directional_deriv).reindex_bounded_family (by rw [mul_one])⟩ wK.1 (rational_matrix_submonoid δ)
      (by rintro _ ⟨y, hy, rfl⟩; exact (hN y fun b m => Submonoid.mem_iInf.1 hy ⟨b, mem_theta_addition_law_iff.2 m⟩).imp fun _ => Eq.symm) t y F (fun i m =>
        let ⟨⟨pair_eq_code_of_equality, P, a', b⟩, c⟩ := a i m; ⟨⟨b ▸ (mp P a').1.2.2, (aut D x transcendence_basis_specialization_step.tor.1.1 _ (b ▸ (mp P a').1.2.2.1)
          ((isUnit_iff_isUnit_det _).1 (y i).isUnit).ne_zero (fixes_residue_of_fixes_generators transcendence_basis_specialization_step.tor.1.2.2 fun z k => b ▸ (mp P a').2 z (h_arg_6730 z k))).2.1, pair_eq_code_of_equality, fun j m' =>
          let ⟨⟨_, P', _, b'⟩, _⟩ := a j m'
          (show Commute (y j) (y i) from Units.ext (show (y j).1 * (y i).1 = (y i).1 * (y j).1 by
            rw [b, b', ← map_mul, mul_comm, map_mul])).map (le_pow_of_exponent_le p)⟩, cm _ (b ▸ aeval_mem_adjoin_singleton _ _), c⟩) l
    exact ⟨i, m768693, j, exists_uniform_theta_exponent, ne, fun q a => (by group : w⁻¹ * (w * le_pow_of_exponent_le p ((y i ^ local_number_field_estimate D.n)⁻¹ * y j ^ local_number_field_estimate D.n) * w⁻¹) * w = le_pow_of_exponent_le p ((y i ^ local_number_field_estimate D.n)⁻¹ * y j ^ local_number_field_estimate D.n)) ▸ (k q a).1⟩
  obtain ⟨F, Δ, a1, -, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := cont_diff_at_smul_fderiv_apply p (by omega)
  obtain ⟨F', Δ', -, evr_100, -, def_100, par_102, auxiliary_height_bound⟩ := cont_diff_at_smul_fderiv_apply (p * F) (by nlinarith)
  have k : ∀ o ∈ rational_matrix_submonoid δ, ∃ j, ∀ i, ∃ A, pairing_condition_of_abs_det_le A = ((Δ * Δ' * p ^ (j + i) : ℕ) : ℚ) • o := fun o m => by
    obtain ⟨j, A, k⟩ := eqv_of_affine_relation (p := p) (α := ((Δ * Δ' : ℕ) : ℚ) • o) (β := 0) one_pos (by
      rw [residue_matrix_eq_map_matrix 0, map_zero, rational_matrix_lift_nat_smul, Nat.cast_mul]
      refine valuation_condition_iff_cartier.2 fun q => ?_
      by_cases c : q.1.1 ∣ F
      · rw [mul_smul]
        exact ((smod_iff_pow_dvd_sub a3).2 (auxiliary_height_bound q (fun c' => q.1.2.not_dvd_one (evr_100.gcd_eq_one ▸ Nat.dvd_gcd c' (c.mul_left p))) o m)).mono
          ((mul_one _).trans_le (padic_inv_norm_le_of_dvd q _))
      · rw [mul_comm, mul_smul]
        exact ((smod_iff_pow_dvd_sub def_100).2 (iterate_two_pow_le_ack q c o m)).mono ((mul_one _).trans_le (padic_inv_norm_le_of_dvd q _)))
    rw [sub_zero, Nat.cast_one, one_smul] at k
    exact ⟨j, fun i => ⟨_, (matrix_cast_smul (p ^ i) A).trans (by rw [← k, smul_smul, smul_smul]; congr 1; push_cast; ring)⟩⟩
  obtain ⟨y, P', mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := exists_adjoin_coeffs_of_valuation_cover s (x := (·.1)) (P := X) (fun _ _ _ => id)
    (fun b => norm_ne_zero_iff.1 ((iR b b.2).1 ▸ one_ne_zero)) fun _ => aeval_X _
  obtain ⟨j, shifted_commutator_sandwich_eq_zero⟩ := k _ (smul_aeval_mem_of_integral (P := X) fun b => (aeval_X (R := ℚ) b.1).symm ▸ (iR b b.2).2)
  obtain ⟨j', mul_106⟩ := k _ (smul_aeval_mem_of_integral (P := P') fun b => by
    rw [h_le_4472, Complex.inv_eq_conj (iR b b.2).1]; exact (iR _ (mem_theta_addition_law_iff.2 (has_prescribed_valuation_exponents.factorization_residue_coordinates starRingAut (mem_theta_addition_law_iff.1 b.2)))).2)
  obtain ⟨A, shifted_commutator_sandwich_eq_zero⟩ := shifted_commutator_sandwich_eq_zero j'
  obtain ⟨B, mul_106⟩ := mul_106 j
  rw [← y2, coe_units_inv, mixed_anticommutator_eq_scaled_delta, add_comm] at mul_106
  rw [aeval_X, smul_smul, ← Nat.cast_mul, mul_assoc, ← pow_add] at shifted_commutator_sandwich_eq_zero mul_106
  refine ⟨Δ * Δ', ?_, _, by positivity, h_loc_9805.2.1, A, B, shifted_commutator_sandwich_eq_zero, mul_106⟩
  rw [show p * F * (1 * p) ^ integer_ring_criterion_of_saturation * p ^ c₁ = F * p ^ (1 + integer_ring_criterion_of_saturation + c₁) by ring] at par_102
  rw [show p * (1 * p) ^ integer_ring_criterion_of_saturation * p ^ c₁ = p ^ (1 + integer_ring_criterion_of_saturation + c₁) by ring] at a2 le_one_sub_inv_mul
  refine (Nat.mul_le_mul le_one_sub_inv_mul (par_102.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ a2) _))).trans ?_
  rw [← pow_succ, ← pow_mul _ (curve_point_bound_of_auxiliary_bounds + 1), ← pow_add, ← pow_mul]
  exact exists_uniform_valuation_bound_of_is_algebraic (by omega)

end finite_scale_index.RankedValueSpace.IntegralPolynomial_2
