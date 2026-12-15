import P.ExistsFractionOfAdjoinEq_M35993
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.PrimeIntegralCondition_M23623
import P.ExistsWitnessOfSmallValuationRadius_M91968
import P.SiegelGeneratorStepCondition_M73960
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation
section
variable {n l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {μ : Fin l → ℤ} {R : Type} [CommRing R] {g g' : transform_compatible n R}
end
section
variable {p : ℕ} {e : Loc p} {Λ : growth_subalgebra.IntegralLieBracketBasis e.l} {b h h' : transform_compatible e.s.N e.K}
end
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p}
omit [Fact p.Prime] in
theorem intermediate_field_of_matrix_finset (good : ideal_matrix_compatibility_1) (grp : integral_prime_condition) (red : prime_integral_condition) (integral_prime_property_1 : prime_integrality_condition) (integral_prime_of_group_and_rationality : level_correspondence_transport_by_sigma_pow) (scaled_ball_mean_le_integral : frobenius_lift_with_prescribed_matrix) (matrix_condition_of_ring_condition : exists_witness_of_small_valuation_radius) (exists_homogeneous_monomial_sum : exists_representative_for_sigma_power) : rational_descent_condition :=
    fun D C g complexity_select_option => by
  obtain ⟨cG, hG, good⟩ := good g.toHomogeneousMonomialCircuit
  obtain ⟨c1, -, grp⟩ := grp D C g complexity_select_option
  obtain ⟨c2, -, red⟩ := red D C g complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, integral_prime_property_1⟩ := integral_prime_property_1 D C g complexity_select_option
  obtain ⟨integer_ring_criterion_of_saturation, -, integral_prime_of_group_and_rationality⟩ := integral_prime_of_group_and_rationality D C g complexity_select_option
  obtain ⟨curve_point_bound_of_auxiliary_bounds, -, scaled_ball_mean_le_integral⟩ := scaled_ball_mean_le_integral D C g complexity_select_option
  obtain ⟨valuation_extension_of_approximation, -, matrix_condition_of_ring_condition⟩ := matrix_condition_of_ring_condition D C g complexity_select_option
  obtain ⟨polynomial_reduction_of_finite_count, -, exists_homogeneous_monomial_sum⟩ := exists_homogeneous_monomial_sum D C g complexity_select_option
  obtain ⟨com_109, matrix_comparison_of_local_data⟩ : ∃ com_109, com_109 = c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + valuation_extension_of_approximation + polynomial_reduction_of_finite_count + cG + 3 := ⟨_, rfl⟩
  have := PolynomialMethods.Y.EtaleSolution.transfer_definable_iff_from_distinguished_model matrix_comparison_of_local_data.le
  have hk : 0 < cG * com_109 := Nat.mul_pos hG (by omega)
  have le : com_109 ≤ cG * (cG * com_109) := (Nat.le_mul_of_pos_left _ hG).trans (Nat.le_mul_of_pos_left _ hG)
  refine ⟨cG * (cG * com_109), Nat.mul_pos hG hk,
    fun p hp e eg hc c₀ Y adic_matrix_lifting_of_estimates Λ P b γ ϱ B ⟨_, ⟨h₀, hW, _, _, m0⟩, σb, h_loc_13039, exists_alg_equiv_of_fixed_values, _⟩ filtration_height_data t1 t2 hB => ?_⟩
  have exists_continuous_polynomial_divided_difference := degree_bound_mul_dvd (p := p) (c := cG) hk
  generalize cG * (cG * com_109) = c at *
  have gi := (grp p e eg (by omega)).1 _ (.inl (.inr rfl))
  obtain ⟨-, -, add_le_mul_add_div⟩ := red p e eg (by omega)
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := integral_prime_property_1 p e eg (by omega)
  replace integral_prime_of_group_and_rationality := integral_prime_of_group_and_rationality p e eg (by omega)
  have σ := e.hH.1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  obtain ⟨h₁, x1, sz, fx, ⟨f, pair_eq_code_of_equality, f1, f2, map_ring_bifiltration_exp_mul_exp⟩, polynomial_atlas_data, exists_simultaneous_valuation_decomposition⟩ := good p e.toLoc (congrArg LocalSubgroupData.toHomogeneousMonomialCircuit eg) (by omega) Λ b ϱ B filtration_height_data t1 t2 hB
  have hb : b ∈ growth_subalgebra.G e.H Λ ⊤ := by
    obtain ⟨-, k, a, k', a', d⟩ := filtration_height_data
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at d
    exact d ▸ mul_mem (mul_mem (growth_subalgebra_mono_1 le_rfl le_top a) (growth_subalgebra.mem_group_of_mem_torus (growth_subalgebra.unit_image_mem _ trivial trivial))) (growth_subalgebra_mono_1 le_rfl le_top a')
  obtain ⟨Q, y⟩ := adic_matrix_lifting_of_estimates.ex (c * (B + 1)) P h₀ b h₁ m0 (let ⟨a, k, c, k', c', d⟩ := x1
    ⟨growth_subalgebra_mono_1 le_top le_rfl a, k, growth_subalgebra_mono_1 le_top le_rfl c, k', growth_subalgebra_mono_1 le_top le_rfl c', d⟩) fun i j => by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul_right (B + 1) (show cG ≤ c by omega))
      rw [hr, pow_add, Matrix.mul_apply, Finset.mul_sum]
      exact sum_mem fun k _ => by
        rw [mul_comm (h₀⁻¹ i k), mul_mul_mul_comm]
        exact mul_mem (sz k j) (mul_mem (pow_mem (natCast_mem _ p) r) (growth_subalgebra.matrix_entry_mem_1 (e.exists_rescaled_parameter_bounds (by omega)) (inv_mem_and_mul_inv σ hW).1 i k))
  obtain ⟨h'', minpoly_eq_of_monic_irreducible, s1⟩ := adic_matrix_lifting_of_estimates.mk' _ _ _ _ _ _ m0 y
  obtain ⟨h, hΛ, s2, k, exists_parity_witness, prime_bound_of_valuation_reduction⟩ := exists_twisted_conjugate_integral_factor (core_hypotheses_twisted_iterate hb σb x1 (c * (B + 1)))
  obtain ⟨Δ, rfl⟩ := scaled_ball_mean_le_integral p e eg (by omega) Λ Q h'' b h minpoly_eq_of_monic_irreducible (s1.symm.trans s2) hΛ ⟨k, exists_parity_witness, prime_bound_of_valuation_reduction⟩
  obtain ⟨w, hw, exists_simultaneous_valuation_decomposition⟩ := exists_simultaneous_valuation_decomposition (c * (B + 1))
  obtain ⟨z, mem_span_bounded_kernel_vectors, exists_common_pullback_ring, finite_of_separating_valuations⟩ := exists_simultaneous_valuation_decomposition _ hΛ s2 ⟨k, growth_subalgebra_mono_1 le_top le_rfl exists_parity_witness, prime_bound_of_valuation_reduction⟩
  have symmetric_shear_conjugation : (0 : ℝ) < cG := Nat.cast_pos.2 hG
  obtain ⟨Z, ev, g', h_le_8508, quadratic_forms_eq_sum_embeddings, on, fg⟩ := matrix_condition_of_ring_condition p e eg (by omega) Λ Q Δ z (p ^ (-1 / cG : ℝ)) mem_span_bounded_kernel_vectors (fun i =>
    le_of_pow_le_pow_left₀ hG.ne' (by positivity) (by
      rw [← Real.rpow_natCast (p ^ _), ← Real.rpow_mul p.cast_nonneg, div_mul_cancel₀ _ symmetric_shear_conjugation.ne', Real.rpow_neg_one]; exact exists_common_pullback_ring i))
    (by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le p1.le (by rw [le_div_iff₀ symmetric_shear_conjugation]; linarith [(Nat.one_le_cast (α := ℝ)).2 hG]))
    (by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul p.cast_nonneg]
      refine Real.rpow_lt_rpow_of_exponent_lt p1 ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ symmetric_shear_conjugation]
      linarith [(Nat.cast_lt (α := ℝ)).2 (show cG < p - 1 by omega)])
  have az := on.2.2.2.2.2
  have h_loc_6352 := is_unit_of_mem_growth_group σ t1.1
  have invariant_form_functional := is_unit_of_mem_growth_group σ on.2.2.2.2.1
  have h_loc_8808 := ((is_unit_of_mem_growth_group σ hΛ).map e.K.subtype.mapMatrix).mul (pair_exponential_eq mem_span_bounded_kernel_vectors)
  have fixed_subfield : MatrixExpression e.H e.μ (ϱ * w) (g' * Δ.k.map fun f => (ev f).1) :=
    ((MatrixExpression.reindex_bounded_family (h_loc_6352.mul (is_unit_of_mem_growth_group σ hw.1)) h_loc_8808 (by rw [← Matrix.mul_assoc]; exact finite_of_separating_valuations)).trans (MatrixExpression.reindex_bounded_family invariant_form_functional h_loc_8808 fg).symm).trans
      ⟨invariant_form_functional, _, Δ.iso.1.1.map (e.w.V.subtype.comp ev).mapMatrix, Δ.iso.2.1.map (e.w.V.subtype.comp ev), rfl⟩
  have constraint_indicator_product : ∀ η ∈ e.eventual_transform_set, ∀ c x h, EtaleSolution (Z.exists_congruent_factor η) c x h → MatrixExpression e.H e.μ h (ϱ * w) := fun η m c x h a =>
    let ⟨k, a, b, d⟩ := (add_le_mul_add_div _ _ _ _ az).2.2.2.2 η m c x h a
    MatrixExpression.trans ⟨isUnit_of_mul_isUnit_left (d ▸ fixed_subfield.u), k, is_unit_of_mem_growth_group σ a, b, d⟩ fixed_subfield.symm
  have h_loc_13736 : ∀ n : ℕ, γ ^ n ∈ e.eventual_transform_set ∧ γ ^ n ∈ exists_subgroup_matrix_decomposition D p 3 := fun n => by
    have : γ ^ n ∈ exists_subgroup_matrix_decomposition D p 3 := Nat.rec (pow_zero γ ▸ K.one_mem_matrix_set) (fun n ih => pow_succ γ n ▸ K.mul_mem_matrix_set ih h_loc_13039) n
    exact ⟨mem_integral_set_of_level_three this, this⟩
  have it : ∀ n : ℕ, ∃ Q', RationalAndLocalMatrixData (e.v.σ ^ n) Q Q' ∧ Y (c * (B + 1)) (P.exists_congruent_factor (γ ^ n)) (h₁.map (e.σ ^ n : e.K ≃+* e.K)) Q' := fun n => by
    induction n with
    | zero =>
      obtain ⟨-, _, _, a, -⟩ := minpoly_eq_of_monic_irreducible
      exact ⟨Q, local_matrix_data_pow_zero a, by rw [pow_zero, witt_lift_one_apply]; exact y⟩
    | succ n ih =>
      obtain ⟨Q', a, a'⟩ := ih
      obtain ⟨_, _, _, _, -, a2, -⟩ := id a
      have shifted_commutator_sandwich_eq_zero := integral_prime_of_group_and_rationality 1
      rw [pow_one] at shifted_commutator_sandwich_eq_zero
      obtain ⟨Q'', a3⟩ := (shifted_commutator_sandwich_eq_zero Q').1 _ _ _ a2
      refine ⟨Q'', ((integral_prime_of_group_and_rationality n Q).2 _ a).2.2.2.1 _ a3, ?_⟩
      rw [pow_succ', pow_succ', ← witt_lift_action_mul]
      exact adic_matrix_lifting_of_estimates.exists_alg_equiv_of_fixed_values _ _ _ _ _ _ a' (((shifted_commutator_sandwich_eq_zero P).2 _ exists_alg_equiv_of_fixed_values).2.1 _ (h_loc_13736 n).1) a3
  refine ⟨f * cG, h₁, Q, Z, Δ, ⟨y, x1⟩, ⟨h_le_8508, ev, g', on.1, on.2.1, fun i => (on.2.2.1 i).trans (Real.rpow_le_rpow_of_exponent_le p1.le ?_),
    Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (Nat.cast_pos.2 (by omega))), on.2.2.2.2⟩,
    ⟨_, _, _, az, fixed_subfield.u, L.SurjectiveParabolicLieEndomorphism.mul ((exists_of_even_theta_bounds σ ℂ).product_automorphism_of_fixed_vectors on.2.2.2.2.1).2 (map_ad_intertwining Δ.iso.1.2 (e.w.V.subtype.comp ev))⟩, fun η j pp affine_row_derivative => ?_, Nat.mul_pos pair_eq_code_of_equality hG, ?_, (mul_dvd_mul f2 (dvd_mul_right _ _)).trans exists_continuous_polynomial_divided_difference, fun i => ?_⟩
  · rw [neg_div, neg_div]
    exact neg_le_neg (one_div_le_one_div_of_le symmetric_shear_conjugation (Nat.cast_le.2 (by omega)))
  · have h1 := adic_matrix_lifting_of_estimates.uniq _ _ _ _ _ _ _ (adic_matrix_lifting_of_estimates.hk _ _ _ _ η pp.1.1 y) (adic_matrix_lifting_of_estimates.fr _ _ _ _ j pp.1.2.1 y) pp.1.2.2 (fx j affine_row_derivative (conjugate_diagonal_sub_one_valuation_lt_one h_loc_6352 affine_row_derivative pp.2.2))
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ quadratic_forms_eq_sum_embeddings).2.2.1 η pp.1.1)).1).2.1 _ (.inl h1))).2.1 _ (.inl ((n1 _ _ quadratic_forms_eq_sum_embeddings).2.2.2.1 j))
    obtain ⟨c', x', h', a'⟩ := (add_le_mul_add_div _ _ _ _ az).1 η pp.1.1
    have h3 := (matrix_expression_mul_map (μ := e.μ) σ hw affine_row_derivative.2 (RingHom.id ℂ)).left h_loc_6352
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (matrix_local_condition_inv h_loc_6352).1, Matrix.one_mul, Matrix.mul_assoc] at h3
    have h4 := ((constraint_indicator_product η pp.1.1 _ _ _ a').trans h3).trans (fixed_subfield.left ((is_unit_of_mem_growth_group σ pp.1.2.1).map e.K.subtype.mapMatrix))
    exact (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a' (az.exists_fraction_of_adjoin_eq j) h4.1 h4.f
  · exact (Nat.mul_le_mul f1 (show cG ≤ p by omega)).trans (pow_succ p cG ▸ Nat.pow_le_pow_right hp.out.pos (by omega))
  · have mul_vec_eq_zero_of_det_ne_zero := map_ring_bifiltration_exp_mul_exp.iterated_finite_family_bound (cG * i)
    have matrix_submodule_bound_combined := twisted_ratio_pow_mem_torus h_loc_6352 polynomial_atlas_data (f * i)
    rw [← pow_mul, mul_left_comm, ← mul_assoc f] at matrix_submodule_bound_combined
    rw [← mul_assoc] at mul_vec_eq_zero_of_det_ne_zero
    generalize f * cG * i = n at *
    obtain ⟨Q', a, a'⟩ := it n
    have h1 := adic_matrix_lifting_of_estimates.uniq _ _ _ _ _ _ _ (adic_matrix_lifting_of_estimates.hk _ _ _ _ _ (h_loc_13736 n).1 y) a' ((n1 _ _ (power_growth_estimate_of_le_pow _ _ _ m0).1).2.2.1 _ (h_loc_13736 n).1) mul_vec_eq_zero_of_det_ne_zero
    obtain ⟨Z', map_zeta_ratio_inv_action⟩ := (integral_prime_of_group_and_rationality n Z).1 _ _ _ az
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ quadratic_forms_eq_sum_embeddings).2.2.1 _ (h_loc_13736 n).1)).1).2.1 _ (.inl h1))).2.1 _
      (.inl ((((integral_prime_of_group_and_rationality n Q).2 _ a).1 _ _ map_zeta_ratio_inv_action).2.2 quadratic_forms_eq_sum_embeddings))
    obtain ⟨c', x', h', a1⟩ := (add_le_mul_add_div _ _ _ _ az).1 _ (h_loc_13736 n).1
    obtain ⟨c₂, x₂, x₃, h₂, a2, a3, -, y', u, u', E, m, root_system_element, d₂, cd₂, α₂, k₂, e1, e2, -⟩ := map_zeta_ratio_inv_action
    have h3 := (matrix_expression_mul_map (μ := e.μ) σ hw matrix_submodule_bound_combined (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).left h_loc_6352
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (matrix_local_condition_inv h_loc_6352).1, Matrix.one_mul] at h3
    have h5 := ((constraint_indicator_product 1 gi.1 _ _ _ (by rw [witt_lift_one_apply]; exact a2)).map (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).symm
    rw [Matrix.map_mul] at h5
    have h4 := ((constraint_indicator_product _ (h_loc_13736 n).1 _ _ _ a1).trans h3).trans h5
    obtain ⟨d₁, cd₁, α₁, k₁, spe_100, finite_prime_condition_of_max_valuation_diff, -⟩ := (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a1 a3 h4.1 h4.f
    have projection_eq_of_bracket_eq_zero : 3 < p := by omega
    obtain ⟨u'', submodule_rank_bound, h_arg_12427⟩ := exists_homogeneous_monomial_sum p e eg (by omega) n _ _ _ m
    obtain rfl : u' = u'' := eq_of_all_level_congruences hp.out projection_eq_of_bracket_eq_zero fun M l => valuation_condition_iff_cartier_1.2 fun q =>
      (valuation_condition_iff_cartier_1.1 (root_system_element M l.1 l.2.2) q).symm.trans (valuation_condition_iff_cartier_1.1 (h_arg_12427 M l.1 l.2.2) q)
    have integral_polynomial_hypothesis_of_aux_conditions : skew_adjoint_of_hermitian_contraction p (α₁⁻¹ * α₂) * (u' * Z.a) = Z.a * γ ^ n := by
      rw [local_matrix_map_mul, Matrix.mul_assoc, ← show Z'.a = skew_adjoint_of_hermitian_contraction p α₂ * (u' * Z.a) from e2, finite_prime_condition_of_max_valuation_diff, ← Matrix.mul_assoc, K.pullback_factor_inv_mul k₁, Matrix.one_mul]
      rfl
    have valuation_map_eq_one_1 := K.mul_mem_matrix_set submodule_rank_bound h_le_8508
    obtain ⟨γ₀, analytic_at_of_local_condition, eval_zero_combination_eq_sq⟩ := K.exists_witness_of_equiv_pullbacks (K.weighted_pullback_comp (K.exists_left_inverse_pullback k₁) k₂) (cd₁.mul_left cd₂) three_pos (K.curve_point_vanishing_of_fiber_hypotheses projection_eq_of_bracket_eq_zero) (by
      rw [← Matrix.mul_one (skew_adjoint_of_hermitian_contraction p _), ← K.mul_inv_of_mem_fiber projection_eq_of_bracket_eq_zero valuation_map_eq_one_1.1, ← Matrix.mul_assoc, integral_polynomial_hypothesis_of_aux_conditions]
      exact K.mul_mem_matrix_set (K.mul_mem_matrix_set h_le_8508 (h_loc_13736 n).2) (K.inv_mem_matrix_set projection_eq_of_bracket_eq_zero valuation_map_eq_one_1))
    have h_loc_14860 : Z.y = arithmeticAction_1 γ₀ y' := by
      rw [← K.matrix_action_eq_arithmetic_action, ← eval_zero_combination_eq_sq, action_iff_mul_action, ← show Z'.y = integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α₂ y' from e1, spe_100, ← action_iff_mul_action, K.inv_mul_of_weighted_pullback k₁, trace_one_ne_zero_of_finite_extension]
      rfl
    refine ⟨fun N => γ₀.1 * u N, skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ₀) * u', C.mul _ (RingEquiv.refl ℂ) _ _ _ _ (fun _ => γ₀.1) m
      ((C.one _ (C.wf _ _ _ _ m).2.1 _ _).2 ⟨γ₀, analytic_at_of_local_condition, h_loc_14860, fun _ _ i j => by simp⟩), fun M a a' => valuation_condition_iff_cartier_1.2 fun q => ?_,
      by rw [← eval_zero_combination_eq_sq, Matrix.mul_assoc, integral_polynomial_hypothesis_of_aux_conditions]⟩
    rw [show integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le (γ₀.1 * u M) = inv_height_bound_iff_mul_mem γ₀ * integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le (u M) from coordinate_map_mul_vec _ _, local_matrix_map_mul]
    exact (cartier_sub_self (norm_nonneg _)).coeff_mul_sub_extremes_mem (valuation_condition_iff_cartier_1.1 (root_system_element M a a') q) (norm_nonneg _) (K.cartier_operator_of_transform _) root_system_element.int
end finite_scale_index.RankedValueSpace
