import P.FiniteConditionOfPrimeIdeal_M14336
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsSiegelStepLift_M90560
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix X MvPowerSeries
open growth_subalgebra.ValuedPolynomialModules (map_mem_of_maps_to_subring)
set_option maxHeartbeats 1000000 in
theorem local_coefficient_matrix_criterion (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 10)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e => LaurentSeriesSpecialization e → ExponentialActionHypotheses e) (prime_ideal_compatibility_holds : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) rational_matrix_algebra_condition) (derivative_transformed_section : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 5)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) satisfies_local_ideal_condition) (integral_prime_property_1 : prime_integrality_condition) (exists_polynomial_split_frame : polynomial_valuation_condition_13) (intermediate_field_ideal_bound : matrix_ideal_generation) : orbit_approximation_matrix_bounds := finite_scale_index.RankedValueSpace.bounded_product_condition.up (
  (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.eve_100 (prime_ideal_compatibility_holds.eve_100 (derivative_transformed_section.eve_100 (local_coefficient_condition.eve_100 integral_prime_property_1 (local_coefficient_bound_1 intermediate_field_ideal_bound))))).mono fun {_ _ p _} e ⟨J, prime_ideal_compatibility_holds, derivative_transformed_section, integral_prime_property_1, _, intermediate_field_ideal_bound⟩ r ok N 𝔞 P sum_range_mul_projector m M c a ha x E₀ o => by
  replace J := J ok
  obtain ⟨pr, w, -⟩ := J.exists_primitive_element_over_basis r N 𝔞
  obtain ⟨x₀, k₀, e0, O, F₀⟩ := J.exists_weierstrass_coordinate_lift sum_range_mul_projector w m c ha o
  obtain rfl := comp_inclusion_injective e0
  obtain ⟨⟨f, k⟩, ⟨F, rfl, rfl⟩, -⟩ := J.intertwining_operator_comparison ha (r := r) pr.wn.1 F₀
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, G₁, ⟨φ₀, l₀, b⟩, q⟩ := filtered_condition_iff.1 F
  obtain ⟨_, _, _, -, -, -, -, -, n, n'⟩ := 𝔞.ok
  have a0 := map_aeval_matrix shifted_commutator_sandwich_eq_zero constantCoeff
  have symmetric_shear_conjugation : k.map constantCoeff ∈ growth_subalgebra.G e.H ⊤ ⊤ := derivative_transformed_section _ a0.1 (by
    obtain ⟨k₁, -, -, mul_height_le_exp_of_log_height, c₃, z, t, -⟩ := sum_range_mul_projector
    obtain ⟨E₁, o₁, e₁⟩ := exists_evaluation_factorization J.binary_cubic_covariant_holds t m
    obtain ⟨E₂, o₂, e₂⟩ := O
    obtain ⟨g, scaled_observable_preserves_invariant_tensors, rfl⟩ := e.integral_matrix_bound_data.split_frame_polynomial_bound _ _ a ha c₃ t.1 _ _ _ _ _ _ o₂ o₁
    refine J.mem_group_of_mul_mem_left (e.w.V.subtype.comp e.ι) (map_mem_of_maps_to_subring e.K.subtype exists_rescaled_parameter_bounds (fun _ _ => trivial) w.1) ?_
    exact (bound_const_mul _ _ _).symm.trans (analytic_growth_of_local_bounds o₂ (e₂.symm.trans (e₁.trans (Matrix.mul_assoc _ _ _).symm))) ▸
      mul_mem (map_mem_of_maps_to_subring e.K.subtype exists_rescaled_parameter_bounds (fun _ _ => trivial) mul_height_le_exp_of_log_height) scaled_observable_preserves_invariant_tensors)
  have g1 : k ∈ growth_subalgebra.G e.H ⊤ ⊤ := by
    rw [← nonsing_inv_mul_cancel_right _ k (analytic_at_det_of_entries (map_aeval_matrix a0 C))]
    refine mul_mem (prime_ideal_compatibility_holds _ C _ (siegel_arithmetic_action_mul shifted_commutator_sandwich_eq_zero (eval_fixed_of_mem (map_aeval_matrix a0 C))) fun i j u => ?_) (map_mem_of_maps_to_subring (A' := ⊤) (C : e.W →+* BasePointFreeForms 1 e.W) (J.exists_ring_maps_with_nilpotent_images (.id _)) (fun _ _ => trivial) symmetric_shear_conjugation)
    have : (k * ((k.map constantCoeff).map C)⁻¹ - 1).map constantCoeff = 0 := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, ← map_weighted_eval_sum_iff (analytic_at_det_of_entries a0), Matrix.map_one _ (map_zero _) (map_one _), sub_eq_zero]
      exact mul_nonsing_inv _ (analytic_at_det_of_entries a0)
    exact not_isUnit_zero ((congrArg IsUnit (congrFun₂ this i j)).mp (u.map constantCoeff))
  have := (J.exists_bounded_degree_coefficients.2 p e.toLoc).2.2.2.2.2.1
  have unit_subspace : transform_compatible_at e a r.φ _ _ := ⟨φ₀, l₀, map_eval_specialization b r.ι r.exists_uniform_valuation_bound_of_is_algebraic.2.1⟩
  obtain ⟨a', ha', κ, h_loc_19066, x', g, G₂, matrix_family_bilinear_form, integral_projection_criterion, s, ⟨φ₁, l₁, b'⟩, q'⟩ := ok.exists_extension_of_transcendence_basis _ (c.pow_left 2) a ha _ _ _ (matrix_bound_of_embedding_weights r) _ r.ρ N _ _ (𝔞.G'.map r.ι)
    ((𝔞.Γ * k).map r.ι) r.res.1 r.res.2.1 (J.thi_100 ha o (J.deriv_eval_eq_sum_linear_coeff_mul_deriv r.matrix_bound_of_embedding_weights.1) analytic_matrix_bounds_refl) (fun v => (r.res.2.2.2 _).2 ⟨f v, by simp⟩) unit_subspace
    (is_unit_of_root_bound (weight_add_degree_le _) r.matrix_bound_of_embedding_weights.1 (map_of_intertwining q r.ι r.exists_uniform_valuation_bound_of_is_algebraic.2.1) (J.differential_bound_of_compatible ha r.matrix_bound_of_embedding_weights.1 r.matrix_bound_of_embedding_weights.2.1 unit_subspace) (analytic_at_det_of_entries (map_aeval_matrix shifted_commutator_sandwich_eq_zero _)) (induced_homology_map mul_106 _)
      (by rw [base_change_compatibility_map]; exact is_unit_of_not_dvd_1 n)) (eventually_comap_eq pr.wn.2 _) (by rw [base_change_compatibility_map]; exact is_unit_of_not_dvd_1 n')
    (lie_endomorphism_compatibility_map (lie_compatibility_left_mul (J.lie_endomorphism_compatibility_pair prime_ideal_compatibility_holds (J.mem_growth_subalgebra_of_generating_system integral_prime_property_1 sum_range_mul_projector)).1 (zero_lie_endomorphism_compatible (J.exists_ring_maps_with_nilpotent_images C) g1)) _) (map_of_intertwining (coeff_mul_sub_extremes_mem q pr.adjoint_commutator_estimate) r.ι r.exists_uniform_valuation_bound_of_is_algebraic.2.1)
  rw [← coordinate_bounds_double_dim, ← coordinate_bounds_map r.exists_uniform_valuation_bound_of_is_algebraic.2.1, coordinate_bounds_mul_right_1 q] at s
  rw [← map_iterate_commute r.exists_uniform_valuation_bound_of_is_algebraic.2.1] at q'
  obtain ⟨al, h_loc_18757⟩ := ok.alg _ (c.pow_left 2) a ha _ _ _ (matrix_bound_of_embedding_weights r) N a' ha' κ _ _ _ (matrix_compatibility_of_subspace_weight r.matrix_bound_of_embedding_weights.1 s)
  have := has_prescribed_valuation_weights_1.prime_quotient_substitution_relations r
  have le : (r.ι.comp f).range ⊔ (r.ι.comp C).range ≤ r.ι.range := sup_le (fun _ ⟨_, e⟩ => ⟨_, e⟩) fun _ ⟨_, e⟩ => ⟨_, e⟩
  have up : ∀ v, IsAlgebraic ↥((r.ι.comp f).range ⊔ (r.ι.comp C).range) v → IsAlgebraic r.ι.range v := fun v h =>
    h.ringHom_of_comp_eq (Subring.inclusion le) (RingHom.id r.O)
      (Subring.inclusion_injective _) rfl
  obtain ⟨Γ', hΓ⟩ := (valuation_eq_one_of_mul_eq_one ((J.g_of_lefschetz_and_symmetric_operators J.pS).pair_double pr).up (padic_subfield_at_zero shifted_commutator_sandwich_eq_zero)).2.1
  obtain ⟨f', k', F', t⟩ := intermediate_field_ideal_bound r _ _ _ x' G₂ _ g (MonotoneOrbitBounds.affine_relations_of_lift e ha' l₁) (exists_polynomial_split_frame p _ _ a'.t ⟨a'.aeval_mem_span_of_quotient_span, a'.tendsto_of_completion_fixed⟩ a'.exists_unique_adic_variable_lift) matrix_family_bilinear_form (fun i => up _ (al i))
    (fun i j => IsAlgebraic.of_smul (y := (p : r.ι.range) ^ (2 * (2 * N + 0))) (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ fun z =>
      r.matrix_bound_of_embedding_weights.1.1.ne_zero (congrArg Subtype.val z))) (by
      have e1 : (g * (coordinate_bounds_double_dim r.φ₁ 𝔞.G 𝔞.Γ N * k).map r.ι * Γ'.map r.ι) i j = (p : r.O) ^ (2 * (2 * N + 0)) * g i j := by
        rw [mul_assoc, ← Matrix.map_mul, hΓ]
        simp [mul_apply, one_apply, apply_ite r.ι, mul_comm]
      exact (congrArg (IsAlgebraic r.ι.range) e1).mp (sum_mem fun l _ => mul_mem (up _ (h_loc_18757 i l)) (isAlgebraic_algebraMap (⟨_, Γ' l j, rfl⟩ : r.ι.range)) :
        ∑ l, _ * r.ι (Γ' l j) ∈ Subalgebra.algebraicClosure r.ι.range r.O))) integral_projection_criterion
    (eventually_comap_eq pr.wn.2 _) b' q'
  have transcendence_basis_specialization_step : power_series_matrix_condition a a' r N κ f f' (k'⁻¹ * coordinate_bounds_double_dim r.φ₁ 𝔞.G 𝔞.Γ N * k) := ⟨x', _, matrix_lift_of_local_data t, by
    rwa [mul_assoc, ← Matrix.map_mul, mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries F'.1)]⟩
  obtain ⟨d, i, I, π, R⟩ := J.pow_100 r N 𝔞
  obtain ⟨z, Y, prime_ideal_matrix_lift, -, -, tr⟩ := R.valuation_eq_one_and_power_bound _ (c.pow_left 2) a ha a' ha' κ f f' k k' _ _ transcendence_basis_specialization_step F ⟨φ₁, l₁, F'⟩
  obtain ⟨t₀, ev, wed_100⟩ := R.ex
  obtain ⟨α, y, -, -, _, E', -, o', -⟩ := tr t₀ ev wed_100
  obtain ⟨y', E'', h_arg_10390⟩ := a'.ex _ (e.ι.comp (constantCoeff.comp f')) _ _ o' fun v h =>
    (DFunLike.congr_fun (R.ev t₀ ev wed_100).2.1 _).symm.trans (congrArg ev ((congrArg i (J.eq_constant_of_derivations_eq_zero ha' h).symm).trans (J.algebraic_relation_of_cofinite_specializations ha' R.pd prime_ideal_matrix_lift h)))
  exact ⟨a', _, ⟨y', κ * P.a, _⟩, ha, ha', m, K.mul_mem_matrix_set h_loc_19066 m, f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨⟨φ₁, l₁, F'⟩, E'', h_arg_10390, rfl⟩, by
    rwa [mul_assoc, K.mul_inv_of_mem_fiber J.binary_cubic_covariant_holds m.1, mul_one]⟩)
end finite_scale_index.RankedValueSpace.BoundedLieFiltration
