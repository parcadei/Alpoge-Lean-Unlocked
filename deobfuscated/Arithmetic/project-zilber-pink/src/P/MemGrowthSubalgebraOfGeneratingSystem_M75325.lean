import P.IsTranscendenceBasisSumElim_M40568
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.LocalProductBound_M37438
import P.EventualPrimeDeterminantBound_M01517
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.X
open Matrix IsHypersurfacePresentation K BoundedLieFiltration IsLocalRing
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection Over)
open growth_subalgebra.ValuedPolynomialModules (map_mem_of_maps_to_subring)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L L' M d : ℕ} {a : AnalyticLocalSection e.w 𝒞 e.s L}
  {a' : AnalyticLocalSection e.w 𝒞 e.s L'} {η : a'.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : transform_compatible D.n ℚ} {P P' Q : WittCoordinateLift e} {b h h' : transform_compatible e.s.N e.K}
  {G G₀ k : transform_compatible e.s.N e.W} {x : a.R →+* e.W}
theorem local_coefficient_of_ideal_condition (w : automorphic_norm_condition_1) (n : ideal_matrix_condition_3) : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) rational_matrix_algebra_condition := finite_scale_index.RankedValueSpace.X.local_coefficient_condition.up ( (valuation_ideal_reduction n).mono fun _ ⟨_, l, u⟩ A _ _ j => u A (affine_relation_system_of_lt_prime w l j fun _ => trivial))
def local_coefficient_scale_condition {h_arg_7954 : ℕ} {h_arg_7919 : PolynomialMethods.Y.BoundedCoefficientFamily} {X : Prop} {S : scale_growth_condition} (_ : X = local_coefficient_condition (h_arg_2719 := h_arg_7954) (Sₜ := h_arg_7919) S) (e : RationalMatrixAlgebraConditions D 𝒞 p) : Prop := S e
namespace PrimeAdicLiftingHypotheses
variable (κ : PrimeAdicLiftingHypotheses e)
include κ
variable (red : local_coefficient_scale_condition (rfl : prime_integral_condition = local_coefficient_condition (h_arg_2719 := _) (Sₜ := _) _) e) (integral_prime_property_1 : local_coefficient_scale_condition (rfl : prime_integrality_condition = local_coefficient_condition (h_arg_2719 := _) (Sₜ := _) _) e)
include integral_prime_property_1
theorem mem_growth_subalgebra_of_generating_system (f : DifferentialGeneratingSystem P h b) : b ∈ growth_subalgebra.G e.H ⊤ ⊤ := by
  obtain ⟨k, -, -, m⟩ := f
  obtain ⟨k', u, t⟩ := (integral_prime_property_1.2 P _ b m).2.1
  have := mul_mem (mul_mem m.1 (t ▸ mul_mem (coordinate_valuation_data u) (growth_subalgebra.mem_group_of_mem_torus (growth_subalgebra.unit_image_mem _ trivial trivial)))) (κ.preserves_sum_symplectic_forms (map_mem_growth_subalgebra_1 m.1)).2.2
  rwa [mul_assoc, mul_assoc _ _ _⁻¹, (κ.preserves_sum_symplectic_forms (map_mem_growth_subalgebra_1 m.1)).1, mul_one, ← mul_assoc, (κ.preserves_sum_symplectic_forms m.1).1, one_mul] at this
include red
theorem differential_generators_of_transform (f : DifferentialGeneratingSystem P h b) {θ} (m : θ ∈ e.eventual_transform_set) : DifferentialGeneratingSystem (P.exists_congruent_factor θ) h b := by
  obtain ⟨k, mk, coordinate_bound_of_growth, w⟩ := f
  obtain ⟨_, w', k', mk', rfl⟩ := (integral_prime_property_1.2 P _ b w).2.2.1 θ m
  obtain ⟨mul_height_le_exp_of_log_height, c, x, t, -⟩ := w
  obtain ⟨-, c', x', t', -⟩ := id w'
  obtain ⟨k₁, -, f₁, s⟩ := (red.2.2 P c _ _ t).2.2.2.2 θ m c' _ _ t'
  have s : e.C k' * k₁ = 1 := ((IsUnit.of_mul_eq_one _ (κ.preserves_sum_symplectic_forms mul_height_le_exp_of_log_height).1).map e.K.subtype.mapMatrix).mul_left_cancel
    (((mul_assoc _ _ _).symm.trans (congrArg (· * k₁) (bound_const_mul _ _ _).symm)).trans (s.symm.trans (mul_one _).symm))
  exact ⟨k * k', mul_mem mk mk', exists_leibniz_correction coordinate_bound_of_growth fun i j l => Subtype.ext
    (ring_bifiltration_of_mul_right f₁ (isUnit_det_of_left_inverse s).isRegular (s ▸ MonotoneOrbitBounds.ring_bifiltration_one) i j l), mul_assoc h k k' ▸ w'⟩
omit integral_prime_property_1
theorem exists_differential_generating_system_3 (prime_ideal_compatibility_holds : rational_matrix_algebra_condition e) (m : CompatibleLevelCorrespondences P h b) (s : e.transform_relation h h') (w : e.CompatibleLieCongruences ⊤ b h' G) : ∃ Q, rational_matrix_point_condition P Q ∧ DifferentialGeneratingSystem Q h' b := by
  obtain ⟨mul_height_le_exp_of_log_height, c, x, t, φ, G₁, l, fb, z⟩ := m
  obtain ⟨k, mk, rfl⟩ := s
  obtain ⟨mk', k, rfl, ack_lower_bounds⟩ := κ.inv_mem_and_exists_lift mk
  have cm := continuous_at_period_matrix (κ.matrix_compatibility_of_twist mul_height_le_exp_of_log_height z w.2.2) (analytic_at_det_of_entries ack_lower_bounds)
  obtain ⟨g, integral_projection_criterion, rfl⟩ := w.2.1
  obtain ⟨g₁, h_arg_14252, s⟩ := κ.differential_bound_of_compatible t.1 κ.ad_mul_vec_decomposition κ.has_lift ⟨φ, l, fb⟩
  have exists_congruent_lift_of_small_coordinates := κ.k.exists_congruent_lift_of_small_coordinates _ _ _ (MonotoneOrbitBounds.affine_relations_of_lift e t.1 l) _ _ _ x (κ.deriv_eval_eq_sum_linear_coeff_mul_deriv κ.ad_mul_vec_decomposition)
  obtain ⟨Z, ⟨lo, f⟩, -⟩ := exists_congruent_lift_of_small_coordinates.2 _ (eval_fixed_of_mem ack_lower_bounds) fun i j q => BoundedLieFiltration.dist_le_of_rare_residue_error κ.has_lift (fun a h => Ideal.mem_span_singleton.1
    ((κ.maximal_ideal_eq_span_prime ▸ maximalIdeal.isMaximal e.W).isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) (by
      have : k⁻¹.map e.valuation_ring_endomorphism * bounded_bilinear_relation_complexity p e.H e.μ e.W = bounded_bilinear_relation_complexity p e.H e.μ e.W * (g * k⁻¹ * g₁⁻¹) := by
        rw [← mul_assoc, ← mul_assoc, cm, s, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (analytic_at_det_of_entries h_arg_14252)]
      have := congrFun₂ this i j
      obtain ⟨n, hn⟩ : ∃ n, (1 - e.H.wt i ⬝ᵥ e.μ).toNat = (1 - e.H.wt j ⬝ᵥ e.μ).toNat + (1 + n) :=
        ⟨(e.H.wt j ⬝ᵥ e.μ - e.H.wt i ⬝ᵥ e.μ - 1).toNat, by have := abs_le.1 (weight_add_degree_le e.toHomogeneousMonomialCircuit j); omega⟩
      rw [bounded_bilinear_relation_complexity, mul_diagonal, diagonal_mul, hn, mul_comm, pow_add, mul_assoc, pow_add, pow_one, mul_assoc] at this
      exact ⟨_, (κ.ad_mul_vec_decomposition.1.pow _).left this⟩)
  obtain ⟨x', ⟨m, Y, ty, f'⟩, -⟩ := exists_congruent_lift_of_small_coordinates.1 Z lo
  obtain ⟨coordinate_local_weight, weierstrass_coordinate_data⟩ := κ.projection_congruent_one t.1 (κ.deriv_eval_eq_sum_linear_coeff_mul_deriv κ.ad_mul_vec_decomposition) m (matrix_lift_of_local_data ty)
  have ae := (κ.g_of_lefschetz_and_symmetric_operators κ.ad_mul_vec_decomposition).extension_condition_of_polynomial_subspace (Z := (p : e.W) • Z) fun i q => lo i (right_ne_zero_of_mul q)
  have f := exists_leibniz_correction f (exists_nonzero_product_inv_mem f' (analytic_at_det_of_entries (siegel_arithmetic_action_mul coordinate_local_weight ae)))
  rw [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries ae)] at f
  have measure_normalization_constant : Y⁻¹.map e.W.subtype ∈ _ := map_weighted_eval_sum_iff (analytic_at_det_of_entries coordinate_local_weight) e.W.subtype ▸ (κ.inv_mem_and_exists_lift (map_mem_of_maps_to_subring e.W.subtype (isUnit_of_mul_isUnit_left (y := 3)
    (by norm_num; exact (κ.g_of_lefschetz_and_symmetric_operators κ.ad_mul_vec_decomposition).log_height_ratio_le)) (fun w _ => w.2) (prime_ideal_compatibility_holds _ (.id _) Y coordinate_local_weight (κ.maximal_ideal_eq_span_prime ▸ weierstrass_coordinate_data)))).1
  obtain ⟨Q, pow_100, t'⟩ := (red.2.2 P c _ _ t).2.2.1 (e.ι.comp x') (fun r => (homogeneous_relation_matrix _ _).1 (map_derivation_det m _ κ.power_series_map_of_derivations.ge r))
    (e.C (h * Y⁻¹.map e.W.subtype))
  obtain ⟨G', φ', l', h_loc_14024⟩ := κ.exists_compatible_transform t.1 κ.ad_mul_vec_decomposition κ.has_lift x'
  refine ⟨Q, ⟨pow_100, c, _, _, _, φ, p, _, ?_, t', ?_, self_adjoint_lie_projection_map ty e.ι (span_nat_cast_le_comap _)⟩, _, mul_mem mk' measure_normalization_constant, ?_, ?_⟩
  · rwa [← tot_100, ← bound_const_mul, mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (analytic_at_det_of_entries coordinate_local_weight), Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  · have := κ.binary_cubic_covariant_holds
    rw [show e.v.ν (p : e.w.V).1 = _ from e.v.hp.2]
    exact pow_lt_self_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast prod_vars_is_homogeneous.one_lt)) (by omega)
  · rw [← map_weighted_eval_sum_iff (analytic_at_det_of_entries ack_lower_bounds), ← Matrix.map_mul]; exact induced_homology_map f _
  · rw [mul_assoc, ← mul_assoc (k.map _), (κ.preserves_sum_symplectic_forms (coordinate_valuation_data mk)).1, one_mul]
    exact ⟨mul_mem mul_height_le_exp_of_log_height (coordinate_valuation_data measure_normalization_constant), c, x', t', φ', G', l', h_loc_14024, frobenius_matrix_product_eq z
      (continuous_at_period_matrix (κ.compatible_locus_of_congruence t.1 κ.ad_mul_vec_decomposition κ.has_lift ⟨φ, l, fb⟩ ⟨φ', l', h_loc_14024⟩ (matrix_lift_of_local_data ty)) (analytic_at_det_of_entries coordinate_local_weight))⟩
end PrimeAdicLiftingHypotheses
theorem local_prime_ideal_condition (k : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 4)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) PrimeAdicLiftingHypotheses) (prime_ideal_compatibility_holds : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) rational_matrix_algebra_condition) (red : prime_integral_condition) (integral_prime_property_1 : prime_integrality_condition) : exists_transformed_differential_generators := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up ( (k.eve_100 (prime_ideal_compatibility_holds.eve_100 (local_coefficient_condition.eve_100 red integral_prime_property_1))).mono
  fun _ ⟨κ, n, r, s⟩ _ _ _ => ⟨fun f => ⟨κ.exists_compatible_lie_congruences f, fun _ t => normalized_coordinates_mem_adjoin t f, fun _ => κ.differential_generators_of_transform r s f,
    fun N _ _ w => twisted_iterate_lie_congruences (κ.mem_growth_subalgebra_of_generating_system s f) w N⟩, fun _ _ => κ.exists_differential_generating_system_3 r n⟩)
end finite_scale_index.RankedValueSpace.X
