import P.SquareCornerBounds_M00159
import P.ExistsBoundedEliminantOfInvariantFamil_M23460

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.R
open Matrix Complex finite_scale_index.L
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples stacked_period_matrix toR exists_derivation_over_algebraic_extension real_matrix_of_int PlaceSpecialization disjoint_average_norm_dist_bounds coefficient_norm_estimate nondegenerate_matrix_conditions_hold)
open SiegelGeometry.number_field_prime_condition_16 (exists_nonzero_twisted_power_sum)
open W (BoundedAlgebraicInteger bounded_complex_family ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation WronskianValuationBounds valuative_differential_condition rational_matrix_bound_2)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter)
open SiegelGeometry.finite_place_chordal_distance_properties.T (real_matrix_of_int_mul_3)
variable {D : IsHypersurfacePresentation} {g B : ℕ} {q : ℚ} {l : transform_compatible D.n ℚ} {r : Fin D.n → upper_half_plane_relation g ℚ} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {y : complex_coordinate_condition D.n ℝ}

theorem exists_differentiable_factor_for_imaginary_det (k : zilber_pink_height_conjecture) (h : IterateGrowthBounds D l r τ B q) (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) {p b : ℕ} (e : (2 * q : ℝ) * b = p) :
    ∃ 𝒥, D.DifferentiablePointGerm 𝒥 ∧ ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ‖𝒥 x‖ ^ 2 * sum_100 D x ^ p = ((τ x).map im).det ^ b := by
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
theorem commute_of_mem_integral_span (sp : analytic_polynomial_condition_4) {ι : Type} [Fintype ι] [DecidableEq ι] {Q A : Matrix ι ι ℝ} {U : Set (Matrix ι ι ℤ)} (hQ : Q.PosDef)
    (hA : A ^ 3 = -A) (hs : A ∈ Submodule.span ℝ (real_matrix_of_int '' U))
    (hU : ∀ u ∈ U, (∀ u' ∈ U, u * u' = u' * u) ∧ (real_matrix_of_int u)ᵀ * Q = -(Q * real_matrix_of_int u)) : complex_function_condition_2 smooth_mollifier_commutator_deriv_bound.toSubring (I • exists_nonzero_twisted_power_sum A) := by
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (real_matrix_of_int '' U)
  choose V v1 v2 using f1
  obtain ⟨T, hT⟩ := (Set.finite_range fun p : _ × ι × ι => |(V p.1 p.2.1 p.2.2 : ℝ)|).bddAbove
  refine ((uniform_integral_matrix_bound sp _).choose_spec ι Q A (Set.range V) 1 1 (max T 2) le_rfl (le_max_right _ _) (mul_one _) hQ hA (by
    rwa [← Set.range_comp, show real_matrix_of_int ∘ V = f from funext v2, f2]) ?_).1
  rintro _ ⟨k, rfl⟩
  exact ⟨fun i j => by rw [one_mul, mul_one]; exact le_max_of_le_left (hT ⟨(k, i, j), rfl⟩),
    Set.forall_mem_range.2 fun k' => (hU _ (v1 k)).1 _ (v1 k'), (hU _ (v1 k)).2⟩
theorem eval_extension_eq_map (k : zilber_pink_height_conjecture) (sp : analytic_polynomial_condition_4) : PolynomialMethods.B.corner_polynomial_specialization_condition := fun D g r τ B q y u h ⟨hy, u1, mem_subfield_of_algebraic_sequence⟩ => by
  have fx : ∀ v : complex_coordinate_condition D.n ℝ, bifiltration_and_deriv_compatibility_of_over 1 *ᵥ v = v := fun v => by rw [show bifiltration_and_deriv_compatibility_of_over 1 = 1 from trace_ratio_one, one_mulVec]
  replace hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over 1) := ⟨hy, fx y⟩
  obtain ⟨𝒥, a, e⟩ := exists_differentiable_factor_for_imaginary_det k h hy (p := 2 * q) (b := 1) (by simp)
  replace e := fun x hx => (e x hx).trans (one_mul _).symm
  refine ⟨𝒥, ⟨a, integral_of_derivation_valuation_bounds h k⟩, ⟨1, one_pos, e⟩, fun γ m δ c1 c2 curve_point_vanishing_of_fiber_hypotheses x hx => ?_⟩
  obtain ⟨B₀, hB⟩ := analytic_on_complex_ball.P.valuation_comparison_of_linear_forms (D := D)
  obtain ⟨C', P⟩ := exists_generated_degree_bound_1 h hB k a one_pos e
  obtain ⟨A, hA⟩ := T.clear (α := of u) fun i j => Finset.dvd_prod_of_mem (fun p : Fin D.n × Fin D.n => (u p.1 p.2).den)
    (Finset.mem_univ (i, j))
  have is_compatible_lie_extension : ((∏ p : Fin D.n × Fin D.n, (u p.1 p.2).den : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_pos fun _ _ => Rat.den_pos _).ne'
  generalize ∏ p : Fin D.n × Fin D.n, (u p.1 p.2).den = N at hA is_compatible_lie_extension
  have z : ∀ k, projective_line_zero_count (A k) = (N : ℝ) • cartier_operator_of_perfect_field (u k) := fun k => funext fun i => by
    simpa [projective_line_zero_count, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hA k) i)
  have map_zeta_ratio_inv_action : ∀ k l, ad D.L ℝ (projective_line_zero_count (A k)) *ᵥ projective_line_zero_count (A l) = 0 := fun k l => by
    rw [z, z, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, real_ad_rat, u1]; ext; simp [cartier_operator_of_perfect_field]
  have determinant_product_equations_of_fintype : y ∈ Submodule.span ℝ (projective_line_zero_count '' Set.range A) := Submodule.span_le.2 (by
    rintro _ ⟨k, rfl⟩
    exact (Submodule.smul_mem_iff _ is_compatible_lie_extension).1 (Submodule.subset_span ⟨_, ⟨k, rfl⟩, z k⟩)) mem_subfield_of_algebraic_sequence
  have unit_equation_ratio_height_le : ∀ k, ad D.L ℝ y *ᵥ projective_line_zero_count (A k) = 0 := fun k => by
    rw [ad_mul_vec_eq_neg_swap, neg_eq_zero]
    exact LinearMap.mem_ker (f := (ad D.L ℝ (projective_line_zero_count (A k))).mulVecLin).1 (Submodule.span_le.2 (by
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact map_zeta_ratio_inv_action k l) determinant_product_equations_of_fintype)
  obtain ⟨m', V, R, conjugate_matrix_action_bound, -⟩ := conjugate_matrix_action_bound h
  obtain ⟨T, hT⟩ := (Set.finite_range fun k => quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count (A k))).bddAbove
  obtain ⟨U', tez_100, twm_100⟩ := exists_integral_orbit_realization h conjugate_matrix_action_bound hy (T := max (max T 2) (max m' (B + ((q : ℚ) : ℝ)))) (k := 1) (U := Set.range A) ⟨determinant_product_equations_of_fintype, by
    rintro _ ⟨k, rfl⟩
    exact ⟨fx _, unit_equation_ratio_height_le k, (hT ⟨k, rfl⟩).trans (by simp), Set.forall_mem_range.2 (map_zeta_ratio_inv_action k)⟩⟩ (by simp) (by simp) (by simp)
  obtain ⟨derivation_coordinate_eq_sum, -, deriv_eq_sub_base_value, -⟩ := (coefficient_norm_estimate g).1 _ (exists_combined_theta_data h hy)
  refine map_sub_sum_zsmul h hB P hy ?_ (commute_of_mem_integral_span sp deriv_eq_sub_base_value (by rw [pow_three, derivation_coordinate_eq_sum, mul_neg_one]) tez_100 fun A a => ⟨(twm_100 A a).2.2.2, ?_⟩) ⟨(γ, δ), m, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ hx
  · rw [corrected_block_apply, ad_complexification]
    refine commute_of_mem_integral_span sp (U := ad D.L ℤ '' Set.range A) (fiber_matrix_pos_def (mem_homogeneous_system_1 hy.1)) (mem_homogeneous_system_1 hy.1).1
      (Submodule.mem_comap (f := matrix_to_derivation_polynomial D.L ℝ).1 (Submodule.span_le.2 ?_ determinant_product_equations_of_fintype)) ?_
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (map_ad_int_eq_real a).symm⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact real_matrix_of_int_injective (by rw [real_matrix_of_int_mul_3, real_matrix_of_int_mul_3, ← map_ad_int_eq_real, ← map_ad_int_eq_real, ← sub_eq_zero, ← ad_mul_vec_eq_commutator, map_zeta_ratio_inv_action, ad_zero_2])
    · have := ad_mul_vec_eq_commutator (L := D.L) y (projective_line_zero_count (A k))
      rw [unit_equation_ratio_height_le, ad_zero_2] at this
      rw [← map_ad_int_eq_real, finite_scale_index.L.finite_type_of_open_fiber_point, affine_map_intertwines]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (scaled_mul_mem_filtration D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        transpose_ad_mul_eq_neg_mul_ad (L := D.L) (projective_line_zero_count (A k)) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have : _ = _ := (twm_100 A a).1
    rw [SiegelGeometry.finite_type_of_open_fiber_point]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * complex_of_rooted_direction_system (τ y) - J (Fin g) ℝ * (twm_100 A a).2.1

end finite_scale_index.polynomial_differentiation_condition_1.R
