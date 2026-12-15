import P.HeightGrowthBoundsMono_M77963
import P.MatrixBoundsOfEntrywiseApprox_M15035
import P.IntegerMatrixCertificateSpec_M43568
import P.OneMatrixAction_M12715

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.HomogeneousCoordinates
open finite_scale_index finite_scale_index.IsHypersurfacePresentation finite_scale_index.L Matrix Filter Topology
open SiegelGeometry (real_matrix_of_int DifferentialHeightData)
variable {D : IsHypersurfacePresentation} {P γ : matrix_transformation_group D.n} {c c' : ℝ} {y : complex_coordinate_condition D.n ℝ} {n a b k : ℕ} {F : ℕ → ℕ}

theorem specialize_action (a : real_matrix_condition D.L D.y₀ γ) (h : D.CompatibleValuationFamily P c y) : D.CompatibleValuationFamily (γ * P) c (arithmeticAction_1 γ y) := ⟨local_approximation_bound.aeval_mem_valuation_subring_2 a h.1, h.2.imp fun χ w => by
  have i := (lift_mul_inv_and_inv_mul (R := ℝ) γ).1
  have k := (R.map_ad_intertwining a.1).scaled_mul_mem_filtration i
  have t := (R.map_ad_intertwining a.1).affine_map_intertwines (y := y) i
  convert w using 1
  change (exists_congruent_lift_of_small_coordinates ℝ (γ * P))ᵀ * -(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L (real_matrix_of_int _ *ᵥ y)) * exists_congruent_lift_of_small_coordinates ℝ (γ * P) = (exists_congruent_lift_of_small_coordinates ℝ _)ᵀ * -(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L y) * exists_congruent_lift_of_small_coordinates ℝ _
  rw [t, lift_mul_eq_lift_add]
  nth_rewrite 2 [← k]
  simp only [transpose_mul, mul_neg, neg_mul, mul_assoc, real_matrix_of_int]
  rw [← mul_assoc (exists_congruent_lift_of_small_coordinates ℝ _⁻¹), (lift_mul_inv_and_inv_mul _).2, one_mul]⟩
theorem reduced_period_matrix_mono (h : D.CompatibleValuationFamily P c y) (l : c' ≤ c) : D.CompatibleValuationFamily P c' y := ⟨h.1, h.2.imp fun _ w => ⟨w.1, w.2.1, fun i j =>
  (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (w.2.2.1 i j), fun m => (mul_le_mul_of_nonneg_right l
    (Finset.sum_nonneg fun i _ => mul_nonneg (w.2.1 i).le (sq_nonneg _))).trans (w.2.2.2 m)⟩⟩
theorem residue_map_dist_bound (h : D.CompatibleValuationFamily P c y) (c0 : 0 < c') (l : 2 * c' ≤ c) : ∀ᶠ y' in 𝓝[D.X] y, D.CompatibleValuationFamily P c' y' := by
  obtain ⟨χ, -, p, a, b⟩ := h.2
  have coeff_add_2 : Continuous (ad D.L ℝ) := (matrix_to_derivation_polynomial D.L ℝ).continuous_of_finiteDimensional
  have t : Continuous fun y => (exists_congruent_lift_of_small_coordinates ℝ P)ᵀ * D.exists_exponential_summability y * exists_congruent_lift_of_small_coordinates ℝ P := (continuous_const.matrix_mul (continuous_const.matrix_mul
    (continuous_const.add ((coeff_add_2.pow 2).const_smul (2 : ℝ)))).neg).matrix_mul continuous_const
  filter_upwards [self_mem_nhdsWithin,
    mab_100 (fun i j => ((t.matrix_elem i j).tendsto y).mono_left nhdsWithin_le_nhds) c0 l p a b] with x m u
  have s : (D.exists_exponential_summability x).IsSymm := (local_approximation_bound.matrix_pos_def_of_mem m).1
  exact ⟨m, χ, by rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, s.eq, Matrix.mul_assoc], p, u⟩
theorem adjoint_orbit_inv {P : matrix_transformation_group n} (h : Adj_101 a P) : Adj_101 a P⁻¹ := fun i j => (h i j).symm
theorem adjoint_orbit_approximation_mul {P Q : matrix_transformation_group n} (h : Adj_101 a P) (h' : Adj_101 b Q) (l : n * (a * b) ≤ k) : Adj_101 k (P * Q) := fun i j =>
  ⟨exists_uniform_residue_bound (by rwa [Fintype.card_fin]) (fun i j => (h i j).1) (fun i j => (h' i j).1) i j,
    exists_uniform_residue_bound (by rwa [Fintype.card_fin, mul_comm b]) (fun i j => (h' i j).2) (fun i j => (h i j).2) i j⟩
theorem adjoint_orbit_approximation_one (h : 1 ≤ a) : Adj_101 a (1 : matrix_transformation_group n) := fun i j => by
  rw [inv_one, and_self, Units.val_one, one_apply]
  split_ifs <;> simp [h]

theorem dist_le_of_rare_residue_error (g : GradedFractionGenerators F) (period_matrix_positive_and_eigen : analytic_matrix_condition_5 F) (separating_coordinates_smul : coordinate_sublattice_1 F) : valuation_reduction_principle (mem_succ_of_bounded_iteration F) := fun D R s => by
  obtain ⟨e1, e2, -⟩ := valuation_derivation_principle.at period_matrix_positive_and_eigen g s 0 1
  obtain ⟨-, -, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := valuation_derivation_principle.at period_matrix_positive_and_eigen g s 2 3
  have vector_submodule_of_matrix := (height_growth_bounds_iterate g s 1).1
  have l : 2 * F^[1] R ≤ F^[2] R := (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter vector_submodule_of_matrix (j := 0) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations vector_submodule_of_matrix (by decide)) le_rfl).trans (iterate_mono_3 g R)
  have analytic_at_of_local_condition : R ≤ F^[2] R := J.iterate_le_succ_level g (a := 0) (by decide) R
  have exists_square_decomposition_of_quartic : F^[2] R ≤ mem_succ_of_bounded_iteration F R := iterate_le_of_le_ninety_nine g le_rfl
  have exists_affine_fourth_power_repr : A 4 (F^[3] R) ≤ mem_succ_of_bounded_iteration F R := (iterate_mono_3 (k := 4) g R).trans (iterate_le_of_le_ninety_nine g le_rfl)
  obtain ⟨B, ⟨nb, -⟩, -⟩ := height_growth_bounds_iterate g s 3
  have separating_coordinates_smul := separating_coordinates_smul D R _ s (J.le_iteration_bound g R)
  generalize F^[1] R = r at e1 e2 vector_submodule_of_matrix l
  generalize F^[2] R = r' at spe_100 finite_prime_condition_of_max_valuation_diff l analytic_at_of_local_condition exists_square_decomposition_of_quartic
  generalize F^[3] R = b at spe_100 finite_prime_condition_of_max_valuation_diff exists_affine_fourth_power_repr B nb
  generalize mem_succ_of_bounded_iteration F R = x at exists_square_decomposition_of_quartic exists_affine_fourth_power_repr separating_coordinates_smul ⊢
  have tendsto_inv_pow_at_top_zero : (0 : ℝ) < r := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) vector_submodule_of_matrix)
  have r1 : (2 : ℝ) * r ≤ r' := by exact_mod_cast l
  have r2 : (0 : ℝ) < r' := by linarith
  have exi_122 : 0 < b := lt_of_lt_of_le (by decide) B
  have bracket_quadratic_form_le := NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (j := 0) le_rfl le_rfl
  have definable_formula_exists_arrays := NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B bracket_quadratic_form_le (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)
  have eva_104 : D.n * ((b * b) ^ (b + 1) * (b * b) ^ b) ≤ x :=
    (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.polynomial_sum_range_bound nb) (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter B (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B bracket_quadratic_form_le (NumberFieldPolynomials_5.ad B (j := 0) le_rfl exi_122)) definable_formula_exists_arrays)).trans exists_affine_fourth_power_repr
  have definable_exists_finite_coefficient_data : (b * b) ^ b ≤ x := (NumberFieldPolynomials_5.up definable_formula_exists_arrays).trans exists_affine_fourth_power_repr
  have weighted_projectors_mul_inverse : ∀ {M γ}, γ ∈ D.norm_kronecker_eq_mul M → real_matrix_condition D.L D.y₀ γ := fun h => (((canonical_heights D _).1 _).1 h).1
  have h_loc_19995 := fun y m => (e1 y m).imp fun P u => residue_map_dist_bound (c' := 1 / r') u (by positivity) (by
    rw [mul_one_div, div_le_div_iff₀ r2 tendsto_inv_pow_at_top_zero]; linarith)
  have h_loc_9570 := reduced_period_matrix_mono e2 (one_div_le_one_div_of_le tendsto_inv_pow_at_top_zero (by linarith : (r : ℝ) ≤ r'))
  have key := fun M m0 m => (finite_prime_condition_of_max_valuation_diff M m0 m).elim fun f u => exists_uniform_polynomial_constant (Γ := D.norm_kronecker_eq_mul M) isPreconnected_connectedComponentIn (fun _ _ h => h.1)
    h_loc_19995 h_loc_9570 (fun γ h y => ⟨_, fun _ => specialize_action (weighted_projectors_mul_inverse h)⟩) f u (Z := fun k => Adj_101 ((b * b) ^ k))
    (fun _ => adjoint_orbit_approximation_one (Nat.pow_pos (Nat.mul_pos exi_122 exi_122))) fun k Q P P' y w u v => adjoint_orbit_approximation_mul w (spe_100 P P' y u v)
      ((Nat.mul_le_mul_right _ nb).trans_eq (by ring))
  refine ⟨fun y m => ?_, separating_coordinates_smul, fun M m0 m => ⟨(key M m0 (m.trans analytic_at_of_local_condition)).2.trans (Subgroup.closure_mono
    fun γ ⟨h, Q, Q', u, v, w⟩ => ⟨h, w ▸ adjoint_orbit_approximation_mul u (adjoint_orbit_inv v) eva_104⟩), fun γ h => ?_⟩⟩
  · obtain ⟨P, u⟩ := h_loc_19995 y m
    obtain ⟨γ, h, w⟩ := (key 3 three_pos ((le_trans (by decide) s.1).trans analytic_at_of_local_condition)).1 P y (u.self_of_nhdsWithin m)
    exact ⟨_, inv_mem h, _, quadratic_form_le_of_wronskian_bound w definable_exists_finite_coefficient_data, reduced_period_matrix_mono (specialize_action (weighted_projectors_mul_inverse (inv_mem h)) (u.self_of_nhdsWithin m))
      (one_div_le_one_div_of_le r2 (Nat.cast_le.2 exists_square_decomposition_of_quartic))⟩
  · obtain ⟨δ, d, w⟩ := (key M m0 (m.trans analytic_at_of_local_condition)).1 _ _ (specialize_action (weighted_projectors_mul_inverse (inv_mem h)) h_loc_9570)
    exact ⟨_, quadratic_form_le_of_wronskian_bound (adjoint_orbit_inv w) definable_exists_finite_coefficient_data, inv_mem (mul_mem (inv_mem (Subgroup.subset_closure ⟨weighted_projectors_mul_inverse d, fun _ _ => one_dvd _⟩))
      (mul_mem (inv_mem h) (one_mem _))), by simpa using d⟩

end PolynomialMethods.multivariate_polynomial_condition_29.HomogeneousCoordinates
