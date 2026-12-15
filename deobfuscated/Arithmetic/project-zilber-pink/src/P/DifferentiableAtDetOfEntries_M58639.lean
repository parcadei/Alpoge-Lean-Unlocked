import P.AlgebraicRelationOfCofiniteSpecializat_M39994

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.R
open Matrix Complex finite_scale_index.L
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples stacked_period_matrix toR exists_derivation_over_algebraic_extension real_matrix_of_int PlaceSpecialization disjoint_average_norm_dist_bounds coefficient_norm_estimate nondegenerate_matrix_conditions_hold)
open SiegelGeometry.number_field_prime_condition_16 (exists_nonzero_twisted_power_sum)
open W (BoundedAlgebraicInteger bounded_complex_family ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation WronskianValuationBounds valuative_differential_condition rational_matrix_bound_2)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter)
open analytic_on_complex_ball.P (norm_leading_coeff_mul_le rebase_carrier local_bound_matrix_image inner_product_bound_pos_1 exists_bounded_polynomial_coefficients gram_det_reassociate coefficient_bound_of_algebraic_independence E exists_nonzero_eval_factor exists_computable_bound)
variable {D : IsHypersurfacePresentation} {g B : ℕ} {q : ℚ} {l : transform_compatible D.n ℚ} {r : Fin D.n → upper_half_plane_relation g ℚ} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {x x' y v : complex_coordinate_condition D.n ℝ} {ξ : complex_coordinate_condition D.n ℂ}

theorem coefficient_matrix_eq_conj_transpose_mul (M : transform_compatible D.n ℂ) : scaled_mul_mem_filtration D.L ℂ * coefficient_bound_of_algebraic_independence D M = Mᴴ * scaled_mul_mem_filtration D.L ℂ := mul_nonsing_inv_cancel_left _ _ analytic_on_complex_ball.P.det_is_unit_1
theorem projective_residue_product_formula {b : complex_coordinate_condition D.n ℝ} (h : b ∈ Lie.exists_ball_differentiable_scaled_chart D.L D.y₀) {s : ℕ} {t : Fin s → ℝ} {c : Fin s → complex_coordinate_condition D.n ℝ} (f : Lie.OrthogonalTripotentDecomposition D.L D.y₀ b t c)
    (q : ∀ a, 0 < 1 - t a ^ 2) : sum_100 D (Lie.projective_residue_value D.L D.y₀ b) = ∏ a, (1 - t a ^ 2) ^ (c a ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ c a) := by
  obtain ⟨B, hB⟩ := analytic_on_complex_ball.P.valuation_comparison_of_linear_forms (D := D)
  have e := lie_matrix_descent _ D.L _ D.mem b h s t c f B hB
  have a := gram_det_reassociate hB (coefficient_bound_of_algebraic_independence D (Lie.analytic_matrix_criterion D.L (Lie.hermitian_pairing_eq_twice_norm_sq D.L D.y₀ b)) * Lie.analytic_matrix_criterion D.L (Lie.hermitian_pairing_eq_twice_norm_sq D.L D.y₀ b))
  rw [Matrix.mul_assoc (coefficient_bound_of_algebraic_independence _ _), ← Matrix.mul_assoc _ (coefficient_bound_of_algebraic_independence _ _), Matrix.mul_assoc _ _ (coefficient_bound_of_algebraic_independence _ _), coefficient_matrix_eq_conj_transpose_mul,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  rw [exists_nonzero_eval_factor, E, ((lie_matrix_norm_bound D _ exists_bounded_polynomial_coefficients).2.2 b h).1]
  refine (congrArg norm (mul_right_cancel₀ (Sym_100.ContinuousMatrices_1.sum_100 hB) a)).trans ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
theorem det_one_sub_sum_projections {ι κ : Type} [Fintype κ] [DecidableEq κ] (e : ι → Matrix κ κ ℝ) (u : ι → ℝ) (h1 : ∀ a, e a * e a = e a)
    (h2 : ∀ a b, a ≠ b → e a * e b = 0) (s : Finset ι) : (1 - ∑ a ∈ s, u a • e a).det = ∏ a ∈ s, (1 - u a) ^ (e a).trace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have z : e a * ∑ b ∈ s, u b • e b = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun b hb => by rw [mul_smul_comm, h2 a b (ne_of_mem_of_not_mem hb ha).symm, smul_zero]
    have i : exists_nonzero_twisted_power_sum (e a) * exists_nonzero_twisted_power_sum (e a) = exists_nonzero_twisted_power_sum (e a) := by rw [← map_mul, h1]
    have t : (e a).trace = (exists_nonzero_twisted_power_sum (e a)).rank := ofReal_injective (by
      rw [ofReal_natCast, ← Sym_100.ContinuousMatrices_1.trace_eq_nat_le_finrank i]; exact AddMonoidHom.map_trace ofRealHom _)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, t, Real.rpow_natCast,
      show 1 - (u a • e a + ∑ b ∈ s, u b • e b) = (1 - u a • e a) * (1 - ∑ b ∈ s, u b • e b) by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -u a • z, det_mul]
    congr 1
    refine ofReal_injective ((ofRealHom.map_det _).trans ?_)
    push_cast
    rw [← det_one_sub_smul_idempotent i, map_sub, map_one]
    exact congrArg (fun M : Matrix κ κ ℂ => (1 - M).det) (Matrix.ext fun i j => ofReal_mul _ _)
theorem quadratic_form_eq_dot_product (hy : y ∈ D.X) (p : v ∈ D.pp y) : quadratic_forms_eq_sum_embeddings D y v = v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ v := by
  rw [quadratic_forms_eq_sum_embeddings, show D.exists_exponential_summability y = -(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L y) from rfl, neg_mulVec, ← mulVec_mulVec, (mem_fiber_iff (mem_homogeneous_system_1 hy)).1 p, mulVec_neg, neg_neg]
theorem dif_105 {κ : Type} [Fintype κ] [DecidableEq κ] {A : complex_coordinate_condition D.n ℝ → Matrix κ κ ℂ} (a : ∀ i j, D.DifferentiablePointGerm fun x => A x i j) :
    D.DifferentiablePointGerm fun x => (A x).det := by
  simp only [det_apply']
  exact RationalBoxApproximation.pointwise_sum_mem (R := RationalBoxApproximation.integral_of_derivation_valuation_bounds D) fun σ _ => mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ (RationalBoxApproximation.mul_prod_mem_lie_word_functional fun i _ => a _ _)
theorem differentiable_matrix_germ (M : transform_compatible D.n ℂ) : D.DifferentiablePointGerm (D.automorphy_factor_pow_ne_zero_and_continuous M) :=
  (RationalBoxApproximation.analytic_derivative_condition_holds_2 (RationalBoxApproximation.canonical_height_criterion lie_norm_bound lie_matrix_norm_bound) (RationalBoxApproximation.analytic_condition_of_graded_generators lie_norm_bound lie_matrix_norm_bound (RationalBoxApproximation.canonical_height_criterion lie_norm_bound lie_matrix_norm_bound)) D).1 M
theorem exists_generic_point_of_prime (hy : y ∈ D.X) : 0 < sum_100 D y := inner_product_bound_pos_1 hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2 hy

variable (h : IterateGrowthBounds D l r τ B q)
include h
theorem dist_le_of_approximates_linear (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (b : bifiltration_and_deriv_compatibility_of_over l *ᵥ v = v) (p : v ∈ D.pp y) :
    real_linear_combination r v * complex_of_rooted_direction_system (τ y) = -(complex_of_rooted_direction_system (τ y) * real_linear_combination r v) ∧ real_linear_combination r (ad D.L ℝ y *ᵥ v) = complex_of_rooted_direction_system (τ y) * real_linear_combination r v := by
  have e1 := fixed_vector_theta_identity h hy b
  have e2 := fixed_vector_theta_identity h hy (prime_ideal_chart_criterion h hy.2 b)
  have j := ((coefficient_norm_estimate g).1 _ (exists_combined_theta_data h hy)).1
  rw [ad_sq_eq_neg hy.1 p, map_neg] at e2
  generalize complex_of_rooted_direction_system (τ y) = J, real_linear_combination r v = A, real_linear_combination r (ad D.L ℝ y *ᵥ v) = R at e1 e2 j
  have a : J * A * J = A := by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (j * A + A * j - (J * e1 - e1 * J + (2 : ℝ) • e2))
  have c : A * J = -(J * A) := by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) j * A * J - J * a
  exact ⟨c, by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (-2⁻¹ : ℝ) • (e1 + c)⟩
theorem exists_period_det_norm_identity (hx : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ * ‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x‖ ^ 2 = sum_100 D y * sum_100 D x ∧
    ‖(τ x - disjoint_average_norm_dist_bounds (τ y)).det‖ ^ 2 * ρ ^ (2 * q : ℝ) = 4 ^ g * (((τ y).map im).det * ((τ x).map im).det) := by
  obtain ⟨b, m, e, antilinear_part_eq⟩ := exists_scaled_comparison_maps hy.1 hx.1
  have s1 : Lie.Sub D.L (LinearMap.eqLocus (bifiltration_and_deriv_compatibility_of_over l).mulVecLin LinearMap.id) := fun u a v b => prime_ideal_chart_criterion h a b
  have fb : bifiltration_and_deriv_compatibility_of_over l *ᵥ b = b := (((lie_norm_bound _ D.L y (mem_homogeneous_system_1 hy.1)).2.2.2.2.2.2 b m).2.2 _ s1 (s1 y hy.2)).1 (e ▸ sub_mem hx.2 hy.2)
  obtain ⟨s, t, c, f, ht, trace_mul_nilpotent_eq_zero⟩ := dehomogenization_coefficient_spec _ D.L y (mem_homogeneous_system_1 hy.1) b m.1
  replace trace_mul_nilpotent_eq_zero : ∀ a, bifiltration_and_deriv_compatibility_of_over l *ᵥ c a = c a := trace_mul_nilpotent_eq_zero _ s1 (s1 y hy.2) fb
  have pc : ∀ a, c a ∈ D.pp y := fun a => (lie_matrix_norm_bound D y hy.1).2.1.le (f.pos a).2.2.1
  have t1 : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 m i) two_ne_zero)
  have com_109 : ∀ a, 0 ≤ c a ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ c a := fun a =>
    quadratic_form_eq_dot_product hy.1 (pc a) ▸ (fiber_matrix_pos_def (mem_homogeneous_system_1 hy.1)).posSemidef.dotProduct_mulVec_nonneg (c a)
  have transfer_invariant_valuation_predicate := (congrArg (sum_100 (norm_leading_coeff_mul_le hy.1)) e).symm.trans (projective_residue_product_formula (D := norm_leading_coeff_mul_le hy.1) m f t1)
  have symmetric_shear_conjugation := exists_generic_point_of_prime (D := norm_leading_coeff_mul_le hy.1) ((rebase_carrier hy.1).ge hx.1)
  refine ⟨_, symmetric_shear_conjugation, transfer_invariant_valuation_predicate.trans_le (Finset.prod_le_one₀ (fun a _ => (Real.rpow_pos_of_pos (t1 a) _).le) fun a _ =>
    Real.rpow_le_one (t1 a).le (sub_le_self _ (sq_nonneg _)) (com_109 a)), local_bound_matrix_image hypersurface_analytic_matrix_condition zilber_pink_height_bound_holds_2 hy.1 hx.1, ?_⟩
  have j := ((coefficient_norm_estimate g).1 _ (exists_combined_theta_data h hy)).1
  have lie : ∀ u v, bifiltration_and_deriv_compatibility_of_over l *ᵥ u = u → bifiltration_and_deriv_compatibility_of_over l *ᵥ v = v → real_linear_combination r (ad D.L ℝ u *ᵥ v) = real_linear_combination r u * real_linear_combination r v - real_linear_combination r v * real_linear_combination r u :=
    fun u v a b => (h.lie u v a b).2.symm
  have ana_103 := fun a => (dist_le_of_approximates_linear h hy (trace_mul_nilpotent_eq_zero a) (pc a)).1
  have r1 : ∀ a, real_linear_combination r (ad D.L ℝ (c a) *ᵥ y) = real_linear_combination r (c a) * complex_of_rooted_direction_system (τ y) := fun a => by
    rw [ad_mul_vec_eq_neg_swap, map_neg, (dist_le_of_approximates_linear h hy (trace_mul_nilpotent_eq_zero a) (pc a)).2, ana_103]
  have def_101 : ∀ a a', a ≠ a' → real_linear_combination r (c a) * real_linear_combination r (c a') = 0 := fun a a' d => by
    have shifted_commutator_sandwich_eq_zero := lie _ _ (trace_mul_nilpotent_eq_zero a) (trace_mul_nilpotent_eq_zero a')
    have mul_106 := lie _ _ (trace_mul_nilpotent_eq_zero a) (prime_ideal_chart_criterion h (trace_mul_nilpotent_eq_zero a') hy.2)
    rw [show ad D.L ℝ _ *ᵥ _ = 0 from (f.mul_vec_eq_zero_iff_of_intertwining a a' d).1, map_zero] at shifted_commutator_sandwich_eq_zero
    rw [show ad D.L ℝ _ *ᵥ ad D.L ℝ _ *ᵥ y = 0 from (f.mul_vec_eq_zero_iff_of_intertwining a a' d).2, map_zero, r1] at mul_106
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (mul_106 * complex_of_rooted_direction_system (τ y) - real_linear_combination r (c a') * ana_103 a * complex_of_rooted_direction_system (τ y) + shifted_commutator_sandwich_eq_zero * complex_of_rooted_direction_system (τ y) * complex_of_rooted_direction_system (τ y)) +
      real_linear_combination r (c a) * real_linear_combination r (c a') * j
  have ist_100 : ∀ a, (4 : ℝ) • real_linear_combination r (c a) ^ 3 = real_linear_combination r (c a) := fun a => by
    have k := congrArg (real_linear_combination r) (f.pos a).2.2.2
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, lie _ _ (trace_mul_nilpotent_eq_zero a) (prime_ideal_chart_criterion h (trace_mul_nilpotent_eq_zero a) (prime_ideal_chart_criterion h (trace_mul_nilpotent_eq_zero a) hy.2)),
      lie _ _ (trace_mul_nilpotent_eq_zero a) (prime_ideal_chart_criterion h (trace_mul_nilpotent_eq_zero a) hy.2), r1] at k
    have := ana_103 a
    generalize complex_of_rooted_direction_system (τ y) = J, real_linear_combination r (c a) = A at k j this
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 : ℝ) • A ^ 3 - A) * j - (k + (3 : ℝ) • (A * A * this) - A * this * A) * J
  obtain ⟨a1, a2⟩ := dist_le_of_approximates_linear h hy fb ((lie_matrix_norm_bound D y hy.1).2.1.le m.1)
  have matrix_directional_derivative : (1 + (2 : ℝ) • real_linear_combination r b).det ^ 2 = (sum_100 (norm_leading_coeff_mul_le hy.1) x ^ (2 * q : ℝ)) ^ 2 := by
    have d0 : (complex_of_rooted_direction_system (τ y)).det ≠ 0 := left_ne_zero_of_mul (by rw [← det_mul, j, det_neg]; simp)
    have d1 : (1 + (2 : ℝ) • real_linear_combination r b).det = (1 - (2 : ℝ) • real_linear_combination r b).det := mul_left_cancel₀ d0 (by
      rw [mul_comm _ (det (1 - _)), ← det_mul, ← det_mul]
      exact congrArg det (by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • a1))
    have d2 : real_linear_combination r b * real_linear_combination r b = ∑ a, t a ^ 2 • real_linear_combination r (c a) ^ 2 := by
      rw [f.sum, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => (Finset.sum_eq_single a (fun a' _ d => ?_) (by simp)).trans ?_ <;>
        simp only [map_smul, smul_mul_smul_comm, sq]
      rw [def_101 _ _ d.symm, smul_zero]
    rw [sq, ← Real.rpow_mul_natCast symmetric_shear_conjugation.le, transfer_invariant_valuation_predicate, ← Real.finsetProd_rpow _ _ fun a _ => (Real.rpow_pos_of_pos (t1 a) _).le]
    nth_rw 1 [d1]
    rw [← det_mul, show (1 - (2 : ℝ) • real_linear_combination r b) * (1 + (2 : ℝ) • real_linear_combination r b) = 1 - ∑ a, t a ^ 2 • (4 : ℝ) • real_linear_combination r (c a) ^ 2 by
      simp only [smul_comm _ (4 : ℝ), ← Finset.smul_sum, ← d2]; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module), det_one_sub_sum_projections _ _ (fun a => by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (4 : ℝ) • (ist_100 a * real_linear_combination r (c a))) fun a a' d => by
        linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (16 : ℝ) • (real_linear_combination r (c a) * def_101 a a' d * real_linear_combination r (c a'))]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Real.rpow_mul (t1 a).le, trace_smul, ← coordinate_map_eq_sum, (h.fraction_field_evaluation y hy _ (trace_mul_nilpotent_eq_zero a)).1 (pc a), quadratic_form_eq_dot_product hy.1 (pc a), smul_eq_mul]
    congr 1
    push_cast
    ring
  obtain ⟨W, tez_100, twm_100⟩ := eventually_analytic_orbit_relation h hx hy
  have frame_residual := (exists_combined_theta_data h hy).2.det_pos
  have x0 := (exists_combined_theta_data h hx).2.det_pos
  have v := compact_chart_density_gluing (M := 1 + (2 : ℝ) • real_linear_combination r b) (Eq.trans (by
    rw [antilinear_part_eq, Lie.hermitian_pairing_eq_twice_norm_sq, map_add (is_analytic_over_of_involution_preserving r), map_smul, ← complexify_linear_combination, ← complexify_linear_combination, Lie.exists_integral_commutator_expansion, a2, ← neg_eq_iff_eq_neg.2 a1, map_add, map_one, transform_two_smul,
      map_neg, map_mul]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_assoc, (isolate_weight_component (exists_combined_theta_data h hy)).2.1, Matrix.mul_smul, smul_neg,
      smul_smul, I_mul_I]
    module) tez_100)
  have n := congrArg (fun M => ‖det M‖) twm_100
  simp only [det_mul, norm_mul, det_sub_conj_eq_im_det, norm_pow, norm_I, Complex.norm_ofNat, mul_one, norm_real, Real.norm_of_nonneg frame_residual.le] at n
  rw [← (pow_left_inj₀ (nonneg_of_mul_nonneg_left (v ▸ by positivity) frame_residual) (by positivity) two_ne_zero).1 matrix_directional_derivative,
    show (4 : ℝ) ^ g = 2 ^ g * 2 ^ g by rw [← mul_pow]; norm_num]
  refine mul_right_cancel₀ frame_residual.ne' ?_
  linear_combination ‖(τ x - disjoint_average_norm_dist_bounds (τ y)).det‖ ^ 2 * v +
    ((τ x).map im).det * (‖(τ x - disjoint_average_norm_dist_bounds (τ y)).det‖ * ‖W.det‖ + 2 ^ g * ((τ y).map im).det) * n
theorem exists_det_difference_representation (k : zilber_pink_height_conjecture) (σ : WittCoordinateLift g) : ∃ f, D.DifferentiablePointGerm f ∧ ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), (τ x - σ).det = f x := by
  choose f a b using integral_of_derivation_valuation_bounds h k
  exact ⟨fun x => (of fun i j => f i j x - σ i j).det, dif_105 fun i j => sub_mem (S := Subring _) (H := RationalBoxApproximation.integral_of_derivation_valuation_bounds D) (a i j)
    ⟨_, differentiableOn_const (σ i j), fun _ _ => rfl⟩, fun x hx => congrArg det (Matrix.ext fun i j => congrArg (· - _) (b i j x hx))⟩
omit h in
theorem analytic_of_finite_condition (k : zilber_pink_height_conjecture) : valuative_descent_condition := fun n g q => by
  refine ⟨max (2 * q.num).toNat 1, q.den, by omega, q.den_pos, fun D l r τ B _ _ h => ?_⟩
  obtain e | ⟨y, hy⟩ := (ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (RationalBoxApproximation.integral_of_derivation_valuation_bounds D), by simp [e]⟩
  have e : (2 * q : ℝ) * q.den = (max (2 * q.num).toNat 1 : ℕ) := by
    have := Rat.num_pos.2 h.inv.2.2.2.2
    rw [show ((max (2 * q.num).toNat 1 : ℕ) : ℝ) = ((2 * q.num : ℤ) : ℝ) from mod_cast (by omega), mul_assoc]
    have := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num q)
    push_cast at this ⊢
    rw [this]
  generalize max (2 * q.num).toNat 1 = p, q.den = b at e
  obtain ⟨f, f1, f2⟩ := exists_det_difference_representation h k (disjoint_average_norm_dist_bounds (τ y))
  have com_109 := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  refine ⟨fun x => (√(sum_100 D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b) : ℝ) * f x ^ b / D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x ^ p,
    analytic_on_complex_ball.P.differentiable_germ_div_pow ((RationalBoxApproximation.integral_of_derivation_valuation_bounds D).mul_mem ⟨_, differentiableOn_const _, fun _ _ => rfl⟩ ((RationalBoxApproximation.integral_of_derivation_valuation_bounds D).pow_mem f1 b)) (differentiable_matrix_germ _) com_109 p, fun x hx => ?_⟩
  obtain ⟨ρ, family_projection_1, -, n1, power_growth_estimate_of_le_pow⟩ := exists_period_det_norm_identity h hx hy
  have frame_residual := (exists_combined_theta_data h hy).2.det_pos
  have symmetric_shear_conjugation := exists_generic_point_of_prime hy.1
  have shifted_commutator_sandwich_eq_zero := norm_pos_iff.2 (com_109 x hx.1)
  replace power_growth_estimate_of_le_pow := congrArg (· ^ b) power_growth_estimate_of_le_pow
  replace n1 := congrArg (· ^ p) n1
  simp only [mul_pow, ← Real.rpow_mul_natCast family_projection_1.le, e, Real.rpow_natCast] at n1 power_growth_estimate_of_le_pow
  rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, norm_real, div_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity), mul_pow]
  field_simp
  linear_combination (‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x‖ ^ 2) ^ p * power_growth_estimate_of_le_pow - (‖(τ x - disjoint_average_norm_dist_bounds (τ y)).det‖ ^ 2) ^ b * n1
variable (k : zilber_pink_height_conjecture) {𝒥 : complex_coordinate_condition D.n ℝ → ℂ} {C : ℝ} {p b : ℕ} (a : D.DifferentiablePointGerm 𝒥) (C0 : 0 < C)
  (e : ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ‖𝒥 y‖ ^ 2 * sum_100 D y ^ p = C * ((τ y).map im).det ^ b)
include C0 e
theorem derivation_criterion_of_generators (hx : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : 𝒥 x ≠ 0 := fun z => by
  have := e x hx
  have x0 := (exists_combined_theta_data h hx).2.det_pos
  rw [z, norm_zero, zero_pow two_ne_zero, zero_mul] at this
  exact absurd this (by positivity)
include k a
theorem cont_diff_and_polynomial_of_linear_generators (hx : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) :
    𝒥 x * star (𝒥 y) * D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x ^ p * ((2 * I) ^ g) ^ b = C * (τ x - disjoint_average_norm_dist_bounds (τ y)).det ^ b := by
  obtain ⟨f, f1, f2⟩ := exists_det_difference_representation h k (disjoint_average_norm_dist_bounds (τ y))
  have com_109 := fun x hx => ((k D y hy.1).2.2.1 x hx).2.1
  have frame_residual := (exists_combined_theta_data h hy).2.det_pos
  have symmetric_shear_conjugation := exists_generic_point_of_prime hy.1
  have n : ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), 𝒥 x * D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x ^ p ≠ 0 ∧ f x ^ b ≠ 0 ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ (x = y → ρ = 1) ∧
      ‖𝒥 x * D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x ^ p / f x ^ b‖ ^ 2 = C * sum_100 D y ^ p / (4 ^ g * ((τ y).map im).det) ^ b * ρ ^ (2 * q * b - p : ℝ) :=
    fun x hx => by
      obtain ⟨ρ, family_projection_1, h_loc_7310, n1, power_growth_estimate_of_le_pow⟩ := exists_period_det_norm_identity h hx hy
      have d := det_period_sub_conj_ne_zero h hx hy
      refine ⟨mul_ne_zero (derivation_criterion_of_generators h C0 e hx) (pow_ne_zero _ (com_109 x hx.1)), f2 x hx ▸ pow_ne_zero _ d, ρ, family_projection_1, h_loc_7310, fun z => ?_, ?_⟩
      · rw [z, show ‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) y‖ = sum_100 D y from rfl, sq] at n1
        exact (mul_eq_right₀ (mul_pos symmetric_shear_conjugation symmetric_shear_conjugation).ne').1 n1
      replace power_growth_estimate_of_le_pow := congrArg (· ^ b) power_growth_estimate_of_le_pow
      replace n1 := congrArg (· ^ p) n1
      have := norm_pos_iff.2 d
      simp only [mul_pow] at n1 power_growth_estimate_of_le_pow
      rw [norm_div, norm_mul, norm_pow, norm_pow, ← f2 x hx, Real.rpow_sub family_projection_1, Real.rpow_mul_natCast family_projection_1.le, Real.rpow_natCast, mul_pow]
      field_simp
      linear_combination ‖𝒥 x‖ ^ 2 * (4 ^ g) ^ b * ((τ y).map im).det ^ b * n1 +
        sum_100 D y ^ p * (4 ^ g) ^ b * ((τ y).map im).det ^ b * e x hx - C * sum_100 D y ^ p * power_growth_estimate_of_le_pow
  have a1 : D.DifferentiablePointGerm fun x => 𝒥 x * D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x ^ p := (RationalBoxApproximation.integral_of_derivation_valuation_bounds D).mul_mem a ((RationalBoxApproximation.integral_of_derivation_valuation_bounds D).pow_mem (differentiable_matrix_germ _) p)
  have a2 : D.DifferentiablePointGerm fun x => f x ^ b := (RationalBoxApproximation.integral_of_derivation_valuation_bounds D).pow_mem f1 b
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, _, -, -, h_le_4472, distinguished_value_2⟩ := n y hy
  rw [h_le_4472 rfl, Real.one_rpow] at distinguished_value_2
  have c : 𝒥 x * D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) x ^ p / f x ^ b = 𝒥 y * D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) y ^ p / f y ^ b := by
    obtain z | z := le_total 0 (2 * q * b - p : ℝ)
    · refine algebraic_relation_of_cofinite_specializations h k hy a1 a2 (fun x hx => ?_) hx
      obtain ⟨-, deformed_anticommutator, ρ, family_projection_1, h_loc_7310, -, delta_le_initial_mul_pow_two⟩ := n x hx
      exact ⟨deformed_anticommutator, pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 (delta_le_initial_mul_pow_two ▸ distinguished_value_2 ▸
        mul_le_mul_of_nonneg_left (Real.rpow_le_one family_projection_1.le h_loc_7310 z) (by positivity))⟩
    · rw [← inv_div, ← inv_div (f y ^ b)]
      refine congrArg Inv.inv (algebraic_relation_of_cofinite_specializations h k hy a2 a1 (fun x hx => ?_) hx)
      obtain ⟨x1, -, ρ, family_projection_1, h_loc_7310, -, delta_le_initial_mul_pow_two⟩ := n x hx
      refine ⟨x1, ?_⟩
      rw [← inv_div, ← inv_div _ (f y ^ b), norm_inv, norm_inv]
      exact inv_anti₀ (norm_pos_iff.2 (div_ne_zero mixed_anticommutator_eq_scaled_delta y2)) (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1
        (delta_le_initial_mul_pow_two ▸ distinguished_value_2 ▸ mul_le_mul_of_nonneg_left (Real.one_le_rpow_of_pos_of_le_one_of_nonpos family_projection_1 h_loc_7310 z) (by positivity)))
  have specialize_coefficients := congrArg ofReal (e y hy)
  rw [div_eq_div_iff (n x hx).2.1 y2, ← f2 x hx, ← f2 y hy, det_sub_conj_eq_im_det, (k D y hy.1).2.1, mul_pow] at c
  generalize ((τ y).map im).det = Y at c specialize_coefficients frame_residual
  push_cast at specialize_coefficients
  rw [← mul_conj', starRingEnd_apply] at specialize_coefficients
  refine mul_right_cancel₀ (pow_ne_zero b (ofReal_ne_zero.2 frame_residual.ne')) ?_
  linear_combination star (𝒥 y) * c + (τ x - disjoint_average_norm_dist_bounds (τ y)).det ^ b * specialize_coefficients

end finite_scale_index.polynomial_differentiation_condition_1.R
