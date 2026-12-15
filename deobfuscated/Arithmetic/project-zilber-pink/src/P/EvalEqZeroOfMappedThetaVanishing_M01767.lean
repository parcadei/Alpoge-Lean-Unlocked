import P.ExistsSpanningFamiliesOfPowerBound_M94286

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B.PolynomialMatrixSpaces
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.R
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system finite_type_of_open_fiber_point real_matrix_of_int PlaceSpecialization coefficient_norm_estimate nondegenerate_matrix_conditions_hold)
open PolynomialMatrix_4 (E Le)
open W (ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over)
open SiegelGeometry.finite_place_chordal_distance_properties.T (real_matrix_of_int_mul_3 real_matrix_inv_mul congruent_iff_eq_add_smul)

theorem eval_eq_zero_of_mapped_theta_vanishing (determinant_product_equations_of_pos : SiegelGeometry.reduced_period_matrix_height_bounds) (det_102 : SiegelGeometry.polynomial_specialization_condition_54) : minimal_prime_count_and_generator_bounds := fun D g r τ B q N R Λ ⟨b, cont_diff_at_smul_fderiv_apply, y, hy, yR⟩ h pow_100 directional_data_of_sequence minor_function_space rational_matrix_to_real_1 is_compatible_lie_extension analytic_function_subring h_arg_9857 hΛ => by
  have fx : ∀ v, bifiltration_and_deriv_compatibility_of_over (1 : transform_compatible D.n ℚ) *ᵥ v = v := fun v => by rw [show bifiltration_and_deriv_compatibility_of_over 1 = 1 from trace_ratio_one, one_mulVec]
  have weighted_projectors_mul_inverse : ∀ a : D.norm_kronecker_eq_mul 1, real_matrix_condition D.L D.y₀ a.1 := fun a => (((canonical_heights D 1).1 _).1 a.2).1
  have affine_relation_system_and : ∀ (a : D.norm_kronecker_eq_mul 1) x, x ∈ D.X → arithmeticAction_1 a.1 x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over 1) := fun a x m => ⟨(weighted_projectors_mul_inverse a).2.le ⟨x, m, rfl⟩, fx _⟩
  obtain ⟨m, V, S, z, hm⟩ := conjugate_matrix_action_bound h
  choose δ hδ using fun a : D.norm_kronecker_eq_mul 1 => exists_uniform_lattice_bound_1 determinant_product_equations_of_pos det_102 b pow_100 directional_data_of_sequence _ (exists_combined_theta_data h (affine_relation_system_and a y hy))
  obtain ⟨ζ, Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := h.exists_common_valuation_denominator
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (real_matrix_of_int '' Z)
  choose W tez_100 twm_100 using f1
  have hs := (Submodule.span ℝ (real_matrix_of_int '' Z)).finrank_le
  have zc : ∀ k, ζ * real_matrix_of_int (W k) = real_matrix_of_int (W k) * ζ := fun k => (Commute.span_left (by
    rintro _ ⟨A', a', rfl⟩
    exact (real_matrix_of_int_mul_3 _ _).symm.trans ((congrArg real_matrix_of_int ((determinant_product_equations_of_fintype A' a').2.2.1 _ (tez_100 k))).trans (real_matrix_of_int_mul_3 _ _))) ζ map_zeta_ratio_inv_action).eq
  rw [← f2, ← funext twm_100] at map_zeta_ratio_inv_action
  clear twm_100 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ (real_matrix_of_int '' Z)) = s at hs W tez_100 map_zeta_ratio_inv_action zc
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_sum, Fintype.card_fin] at hs
  have hP := exists_adjoin_coeffs_of_valuation_cover cont_diff_at_smul_fderiv_apply yR
  generalize (1 : matrix_transformation_group D.n) = P at hP
  have m0 := Nat.cast_ne_zero (R := ℝ).2 z.m0.ne'
  let A : D.norm_kronecker_eq_mul 1 → Fin D.n ⊕ Fin s → upper_half_plane_relation g ℤ := fun a u => u.elim (fun i => sum_mul_vec_smul S (a.1.1 *ᵥ P.1ᵀ i)) W
  let d : D.norm_kronecker_eq_mul 1 → Option (Fin D.n ⊕ Fin s) → upper_half_plane_relation g ℤ := fun a o => o.elim (of fun i j => (δ a).1 i j % N)
    fun u => (δ a).1 * A a u * (δ a)⁻¹.1
  have key : ∀ a b, d a = d b → (∀ i j, a.1.1 i j % 3 = b.1.1 i j % 3) → a.1 * b.1⁻¹ ∈ Λ := fun a b e e' => by
    let φ : D.norm_kronecker_eq_mul 1 → upper_half_plane_relation g ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ := fun a => LinearMap.mulRight ℝ (real_matrix_of_int (δ a)⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (real_matrix_of_int (δ a).1)
    have e1 : ∀ u : Fin D.n ⊕ Fin s, φ a (real_matrix_of_int (A a u)) = φ b (real_matrix_of_int (A b u)) := fun u => by
      have := congrArg real_matrix_of_int (congrFun e (some u))
      simp only [d, Option.elim, real_matrix_of_int_mul_3] at this
      exact this
    have e2 : φ a ζ = φ b ζ := LinearMap.eqOn_span (by rintro _ ⟨k, rfl⟩; exact e1 (.inr k)) map_zeta_ratio_inv_action
    have spe_100 : ∀ x, φ a (real_linear_combination r (arithmeticAction_1 a x)) = φ b (real_linear_combination r (arithmeticAction_1 b x)) := fun x => by
      obtain ⟨c, rfl⟩ := exists_transpose_row_expansion P x
      simp only [arithmeticAction_1, mulVec_sum, mulVec_smul, map_sum, map_smul, ← cast_mul_vec]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (smul_right_injective _ m0 ?_)
      simpa only [A, Sum.elim_inl, z.hR, map_smul] using e1 (.inl i)
    refine hΛ _ ((δ a)⁻¹ * δ b) (congruent_iff_eq_add_smul.2 ?_) ⟨((canonical_heights D 3).1 _).2 ⟨weighted_projectors_mul_inverse (a * b⁻¹), fun i j => ?_⟩, fun x hx => ?_⟩
    · rw [← SiegelGeometry.finite_place_chordal_distance_properties.T.inverse_product_iterate_bound (δ a), Submonoid.coe_mul, map_mul, map_mul, congruent_iff_eq_add_smul.1 (show SiegelGeometry.congruent_at_prime N (δ b).1 (δ a).1 from fun i j =>
        Int.ModEq.dvd (congrFun (congrFun (congrFun e none) i) j))]
    · rw [Units.val_mul, ← Units.mul_inv b.1, ← sub_mul, mul_apply]
      exact Finset.dvd_sum fun k _ => (Int.ModEq.dvd (e' i k).symm).mul_right _
    have f : arithmeticAction_1 a.1 (arithmeticAction_1 b.1⁻¹ x) ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over 1) := affine_relation_system_and a _ (affine_relation_system_and b⁻¹ x hx).1
    have hx : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over 1) := ⟨hx, fx x⟩
    have := spe_100 (arithmeticAction_1 b.1⁻¹ x)
    rw [← mul_mem_add_grading b.1, mul_inv_cancel, arithmetic_action_one] at this
    rw [siegel_arithmetic_action_mul _ _ (exists_combined_theta_data h hx), ← (coefficient_norm_estimate g).2.1 (SiegelGeometry.number_field_prime_condition_16.valuation_estimate_action nondegenerate_matrix_conditions_hold (δ a) (exists_combined_theta_data h f)).1 (SiegelGeometry.number_field_prime_condition_16.valuation_estimate_action nondegenerate_matrix_conditions_hold (δ b) (exists_combined_theta_data h hx)).1 (by
      rw [SiegelGeometry.finite_place_chordal_distance_properties.T.symplectic_action_mem_and_intertwine nondegenerate_matrix_conditions_hold _ (exists_combined_theta_data h f), SiegelGeometry.finite_place_chordal_distance_properties.T.symplectic_action_mem_and_intertwine nondegenerate_matrix_conditions_hold _ (exists_combined_theta_data h hx), (unit_equation_ratio_height_le _ f).2, (unit_equation_ratio_height_le _ hx).2]
      change φ a _ = φ b _
      rw [map_add, map_add, map_smul, map_smul, e2, coordinate_map_eq_sum, coordinate_map_eq_sum, this]), ← siegel_arithmetic_action_mul _ _ (exists_combined_theta_data h f), inv_mul_cancel, one_action_witt_lift, mul_mem_add_grading]
  have has_prime_valuation_power_bound : 3 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ν = (B + q) * (m ^ 2 * (R ^ 5 * (1 + 2 * R ^ 7))) + R := ⟨_, rfl⟩
  have denominator_ne_zero_and_spec := (Nat.le_add_right _ R).trans hν.ge
  have h_loc_23940 := (Nat.le_add_left R _).trans hν.ge
  have sp : ∀ (a : D.norm_kronecker_eq_mul 1) x, (m : ℝ) • real_linear_combination r x ∈ Submodule.span ℝ (Set.range fun u => real_matrix_of_int (A a u)) := fun a x => by
    obtain ⟨c, e⟩ := exists_transpose_row_expansion P (arithmeticAction_1 a.1⁻¹ x)
    replace e := congrArg (arithmeticAction_1 a.1) e
    rw [← mul_mem_add_grading, mul_inv_cancel, arithmetic_action_one] at e
    rw [e]
    simp only [arithmeticAction_1, mulVec_sum, mulVec_smul, map_sum, map_smul, ← cast_mul_vec, Finset.smul_sum]
    exact sum_mem fun k _ => by
      rw [smul_comm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl k, z.hR _⟩)
  have sz : ∀ a u i j, |(((δ a).1 * A a u * (δ a)⁻¹.1) i j : ℝ)| ≤ E 7 R * ν := fun a => hδ a _ (A a) ν
    (Nat.cast_pos.2 (by omega)) fun u => by
      have f := affine_relation_system_and a y hy
      obtain i | i := u
      · obtain ⟨evr_100, blm_100⟩ := z.sum_sq_norm_inner_matrix_mul_vec_eq h f (fx (polynomial_differentiation_condition_1.projective_line_zero_count (a.1.1 *ᵥ P.1ᵀ i)))
        rw [show quadratic_forms_eq_sum_embeddings D (arithmeticAction_1 a y) (polynomial_differentiation_condition_1.projective_line_zero_count (a.1.1 *ᵥ P.1ᵀ i)) = quadratic_forms_eq_sum_embeddings D y (polynomial_differentiation_condition_1.projective_line_zero_count (P.1ᵀ i)) by
          rw [cast_mul_vec]; exact finite_scale_index.polynomial_differentiation_condition_1.A.Is.quadratic_forms_eq_sum_embeddings (m := D.mem) (m' := D.mem) ⟨(lift_mul_inv_and_inv_mul a.1).1, mul_ad_eq_ad_mul (weighted_projectors_mul_inverse a)⟩ y _, Rat.cast_natCast] at blm_100
        refine ⟨evr_100, blm_100.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hP i) (sq_nonneg _)) (by positivity)).trans
          (by exact_mod_cast denominator_ne_zero_and_spec)), ?_⟩
        show _ * real_matrix_of_int (sum_mul_vec_smul S _) * _ ∈ _
        rw [z.hR, mul_smul_comm, smul_mul_assoc, operator_relations_of_anticommutation h fx f]
        exact sp a _
      · have evr_100 := specialization_cast_real_iff.2 (determinant_product_equations_of_fintype _ (tez_100 i)).2.1
        have c : complex_of_rooted_direction_system (τ (arithmeticAction_1 a y)) * real_matrix_of_int (W i) = real_matrix_of_int (W i) * complex_of_rooted_direction_system (τ (arithmeticAction_1 a y)) := by
          rw [(unit_equation_ratio_height_le _ f).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (determinant_product_equations_of_fintype _ (tez_100 i)).2.2.2 _ f.2, zc]
        refine ⟨evr_100, (real_matrix_descent_eq_int_cast (exists_combined_theta_data h f) evr_100 c).trans_le (by exact_mod_cast (determinant_product_equations_of_fintype _ (tez_100 i)).1.trans (Nat.cast_le.2 (minor_function_space.trans h_loc_23940))), ?_⟩
        show _ * real_matrix_of_int (W i) * _ ∈ _
        rw [c, mul_assoc, ((coefficient_norm_estimate g).1 _ (exists_combined_theta_data h f)).1, mul_neg_one]
        exact neg_mem (Submodule.subset_span ⟨.inr i, rfl⟩)
  have dyadic_quadratic_valuation_bound : ∀ (x : ℤ) (k : ℕ), 0 < k → k ≤ R → |((x % k : ℤ) : ℝ)| ≤ (E 7 R * ν + R : ℕ) := fun x k com_109 shifted_commutator_sandwich_eq_zero => by
    exact_mod_cast (abs_of_nonneg (Int.emod_nonneg x (by omega))).trans_le ((Int.emod_lt_of_pos x (by omega)).le.trans
      (Nat.cast_le.2 (shifted_commutator_sandwich_eq_zero.trans (Nat.le_add_left R (E 7 R * ν)))))
  obtain ⟨T, t1, t2⟩ := factorial_cardinality_bound (ι := (Option (Fin D.n ⊕ Fin s) × power_series_order_ideal g × power_series_order_ideal g) ⊕ Fin D.n × Fin D.n) Λ (D.norm_kronecker_eq_mul 1) (E 7 R * ν + R)
    (fun a => Sum.elim (fun i => d a i.1 i.2.1 i.2.2) fun i => a.1.1 i.1 i.2 % 3) (fun a => by
      rintro (⟨_ | u, i, j⟩ | ⟨i, j⟩)
      · exact dyadic_quadratic_valuation_bound _ N is_compatible_lie_extension analytic_function_subring
      · exact (sz a u i j).trans (by exact_mod_cast Nat.le_add_right _ _)
      · exact dyadic_quadratic_valuation_bound _ 3 three_pos has_prime_valuation_power_bound)
    fun a b e => key a b (funext fun o => Matrix.ext fun i j => congrFun e (.inl (o, i, j))) fun i j => congrFun e (.inr (i, j))
  refine ⟨h_arg_9857, T, t1.trans (PolynomialMatrix_4.up (j := 8) ?_), fun γ a => t2 γ (((canonical_heights D 1).1 γ).2 ⟨a, fun i j => by simp⟩)⟩
  have n1 := cont_diff_at_smul_fderiv_apply.1
  have m1 : m ≤ E 7 R := PolynomialMatrix_4.up (hm.trans (PolynomialMatrix_4.valuation_comparison_of_relations b (Le.pow (.measure_singleton_eq_zero minor_function_space) (Le.add (.measure_singleton_eq_zero n1) .exists_exponential_counting_parameters))))
  have s1 : s ≤ E 7 R := PolynomialMatrix_4.up (hs.trans (PolynomialMatrix_4.valuation_comparison_of_relations b (Le.mul (Le.add (.measure_singleton_eq_zero directional_data_of_sequence) (.measure_singleton_eq_zero directional_data_of_sequence)) (Le.add (.measure_singleton_eq_zero directional_data_of_sequence) (.measure_singleton_eq_zero directional_data_of_sequence)))))
  have a1 := PolynomialMatrix_4.exists_alg_hom_of_relations 7 n1
  have a2 := PolynomialMatrix_4.exists_alg_hom_of_relations 7 directional_data_of_sequence
  have a3 := PolynomialMatrix_4.exists_alg_hom_of_relations 7 minor_function_space
  have le_one_sub_inv_mul := PolynomialMatrix_4.exists_alg_hom_of_relations 7 rational_matrix_to_real_1
  have iterate_two_pow_le_ack := PolynomialMatrix_4.le_expansion 7 R
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_option, hν]
  refine PolynomialMatrix_4.con_101 b ?_
  generalize E 7 R = X at m1 s1 a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack ⊢
  have iterate_ack_le_higher_ack := le_refl X
  repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (apply Le.bounded_projection_nat_cast; decide) | apply Le.add | apply Le.mul | apply Le.pow

end PolynomialMethods.B.PolynomialMatrixSpaces
