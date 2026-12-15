import P.AevalPreservesCongruence_M47403

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open Matrix finite_scale_index.L
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds ThetaLevelHypotheses SubspaceDivisorData GermExpressionBound valuative_differential_condition)
open N.A (ApproximateQuadraticForm LocalProjectiveCoordinates BoundedLieFiltration Dual OrbitChartFamily PolynomialExpressionBound transfer_invariant_valuation_predicate mem_orbit_chart_family_iff orbit_chart_family_le orbit_chart_family_antitone mem_orbit_chart_family_self approximate_quadratic_form_smul_diag)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix summand_witt_lift matrix_family_regular_at quotient_mk_eq_of_eventually_eq exists_image_pair_of_cartier)
open scoped N.monodromy_comparison_condition
variable {D : IsHypersurfacePresentation} {T C : ℕ} {x y h : complex_coordinate_condition D.n ℝ} {t : transform_compatible D.n ℚ}

theorem fixed_of_rational_matrix_bound (c : 3 ≤ C) (s : Adj_101 D T C y x h) (a : N.ProductFieldAutomorphism D (bifiltration_and_deriv_compatibility_of_over t)) (d : rational_matrix_bound_2 T t) (e : bifiltration_and_deriv_compatibility_of_over t *ᵥ y = y) : bifiltration_and_deriv_compatibility_of_over t *ᵥ h = h := by
  obtain ⟨q, q0, bracket_quadratic_form_le, d⟩ := d
  obtain ⟨P, b, ψ, S, B, rfl⟩ := exists_bounded_witt_lift s
  have S' := aeval_preserves_congruence S B.1 (lie_self h)
  refine S'.exists_base_coordinates_of_galois_stable_line (t := (bifiltration_and_deriv_compatibility_of_over t).mulVecLin) (surjective_mul_vec_of_automorphism a) (map_commutator_expansion_1 a) (fun v => (coordinate_matrix_equivariant a _ v).symm.trans (congrArg (coordinate_field_condition_matrix D · _) e))
    fun i j l => by_contra fun z => ?_
  have shifted_commutator_sandwich_eq_zero := (card_self_prod_le (exists_integer_valuation_specialization (coordinate_mem_field_1 (P := P) j) (smul_mul_vec_mem_laurent_space d (coordinate_mem_field_1 (P := P) i))) (by
    rw [map_smul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 q0.ne') z)).trans (S'.C.triple_iterate_le_of_ack_bound _ _)
  have mul_106 := quadratic_form_map_mul_vec a (summand_witt_lift D h x) (exists_common_pullback_ring P i) (exists_common_pullback_ring P i)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := fun i => (dynamical_setting_of_local_bounds S (some i) (mem_orbit_chart_family_self i)).trans (mul_le_mul_of_nonneg_left (B.2.2 i) (sq_nonneg _))
  obtain ⟨k, e1, e2⟩ := S.exists_nonzero_unit_weight_parametrization (some i)
  have scaled_product_le_scaled_sq := S.field_tower_derivation_property_of_uniformity (some j) k (by omega)
  have t2 := B.2.1
  have c' : (3 : ℝ) ≤ C := by exact_mod_cast c
  have q' : (q : ℝ) ≤ T := by exact_mod_cast bracket_quadratic_form_le
  have connected_invariant_open_comparison : Real.exp (-ψ (b (some j))) * Real.exp (-ψ (b (some i))) * T ^ 3 ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_log (show (0 : ℝ) < T ^ 3 by positivity), ← Real.exp_add, Real.exp_le_one_iff, Real.log_pow]
    push_cast
    nlinarith [Real.log_natCast_nonneg T]
  rw [e] at mul_106
  rw [approximate_quadratic_form_smul_diag, mul_106] at shifted_commutator_sandwich_eq_zero
  replace shifted_commutator_sandwich_eq_zero := shifted_commutator_sandwich_eq_zero.trans (mul_le_mul (ad_mul_vec_eq_inclusion_mul_ad_mul_projection j) (mul_le_mul (pow_le_pow_left₀ q.cast_nonneg q' 2) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection i) (S'.C.dot_mul_vec_nonneg_of_mem _)
    (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (S'.C.dot_mul_vec_nonneg_of_mem _)) (by positivity))
  have card_orthogonal_set_le := ((mul_le_mul_of_nonneg_right shifted_commutator_sandwich_eq_zero (sq_nonneg (T : ℝ))).trans_eq (by ring)).trans
    (pow_le_pow_left₀ (by positivity) connected_invariant_open_comparison 2)
  nlinarith

theorem analytic_differential_criterion_6 : adjoint_approximation_fixed_point_transfer := fun _ => ⟨3, by norm_num, fun _ _ _ _ _ _ _ _ c s a => fixed_of_rational_matrix_bound c s a.1⟩

theorem adjoin_generator_comparison (h x : complex_coordinate_condition D.n ℝ) : summand_witt_lift D (-h) (summand_witt_lift D h x) = x := by simpa only [neg_neg] using (auxiliary_minor_bound D).inv (-h) x

theorem fixed_summand_witt_lift {g : transform_compatible D.n ℝ} (a : N.ProductFieldAutomorphism D g) (e : g *ᵥ h = h) (k : g *ᵥ y = y) : g *ᵥ summand_witt_lift D h y = summand_witt_lift D h y :=
  (auxiliary_minor_bound D).iterated_ratio_analytic_criterion h (LinearMap.eqLocus g.mulVecLin LinearMap.id)
    (fun v (m : g *ᵥ v = v) => show g *ᵥ ⁅h, v⁆ = ⁅h, v⁆ by rw [map_commutator_expansion_1 a, e, m]) y k

theorem quadratic_form_le_of_wronskian_bound (s : Adj_101 D T C y x h) {Z : ℕ} (k : WronskianValuationBounds D Z y) (v : complex_coordinate_condition D.n ℝ) : 𝐐[D, x] v v ≤ (Z + 1) * T * 𝐐[D, y] v v := by
  obtain ⟨P, b, ψ, S, B, rfl⟩ := exists_bounded_witt_lift s
  have t2 := B.2.1
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  refine canonical_height_reduction S B.1 (fun i => ?_) v
  rcases i with _ | i
  · rw [S.z.1, S.z.2.1, Real.exp_zero]
    nlinarith
  have shifted_commutator_sandwich_eq_zero := (canonical_height_matrix_bound k (coordinate_mem_field_1 i) ((exists_common_pullback_ring P).ne_zero i)).trans (mul_le_mul_of_nonneg_left
    ((dynamical_setting_of_local_bounds S (some i) (mem_orbit_chart_family_self i)).trans (mul_le_mul_of_nonneg_left (B.2.2 i) (sq_nonneg _))) z)
  rw [Real.exp_neg, inv_pow, mul_left_comm, one_le_inv_mul₀ (by positivity)] at shifted_commutator_sandwich_eq_zero
  linarith

theorem analytic_condition_of_finset (u : analytic_derivative_condition_22) : wronskian_bounded_approximation := fun n => by
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u 3 n
  refine ⟨1 + c + n + 1 + 1, fun D X l s d B t y a ⟨q, q0, bracket_quadratic_form_le, exi_145⟩ m => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + B) l s (d.trans (by exact_mod_cast Nat.le_add_right X B)) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := (finite_family_of_ordered_iso_1 a).1
  have e := fixed_of_rational_matrix_bound le_rfl S r ⟨q, q0, by omega, exi_145⟩ m.2
  obtain ⟨P, b, ψ, -, K, specialize_coefficients⟩ := exists_bounded_witt_lift S
  refine ⟨x, ⟨K.1, ?_⟩, K.wronskian_bounds_of_group_data (by exact_mod_cast t2.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun Z k => ?_⟩
  · have := fixed_summand_witt_lift (h := -h) r (by rw [mulVec_neg, e]) m.2
    rwa [specialize_coefficients, adjoin_generator_comparison] at this
  have p : (0 : ℝ) ≤ X + B := by positivity
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have Y : (2 : ℝ) ≤ X + B + Z + 2 := by linarith
  have matrix_submodule_bound_combined : (T : ℝ) ≤ (X + B + Z + 2) ^ c := by exact_mod_cast t2.trans (Nat.pow_le_pow_left (by omega) c)
  have shifted_commutator_sandwich_eq_zero := (quadratic_form_le_of_wronskian_bound S k y).trans (zero_free_polydisc_mul Y (zero_free_polydisc_mul Y (i := 1) (by rw [pow_one]; linarith) matrix_submodule_bound_combined T.cast_nonneg)
    ((quadratic_value_le_dimension (mem_homogeneous_system_1 m.1)).trans (nat_cast_le_pow_of_le l Y)) ((matrix_reduction_of_auxiliary_bounds m.1).dot_mul_vec_nonneg_of_mem _))
  have mul_106 := zero_free_polydisc_add Y shifted_commutator_sandwich_eq_zero (((quadratic_value_le_dimension (mem_homogeneous_system_1 K.1)).trans (nat_cast_le_pow_of_le l Y)).trans (pow_le_restrict_scalars Y (by omega)))
  rw [deriv_div_sub_of_eigenvectors, quadratic_form_eq_neg_dot_product]
  linarith [zero_free_polydisc_add Y mul_106 mul_106, (matrix_reduction_of_auxiliary_bounds K.1).quadratic_sub_le y x]

theorem analytic_differential_of_polynomial_method : analytic_condition_of_derivative_continuity := fun _ u _ => analytic_condition_of_finset u

end finite_scale_index.polynomial_differentiation_condition_1.U
