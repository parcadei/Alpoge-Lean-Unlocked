import P.CompatibleLevelOperators_M31397
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.BoundedProductCondition_M94339
import P.EventualPrimeDeterminantBound_M09601
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.Y
open Matrix K A MvPowerSeries
open BoundedLieFiltration (map_aeval_matrix eval_fixed_of_mem analytic_at_det_of_entries siegel_arithmetic_action_mul one_action_witt_lift induced_homology_map map_weighted_eval_sum_iff map_canonical_polynomial)
open MonotoneOrbitBounds (PrimeAdicLiftingHypotheses self_adjoint_lie_projection_map self_adjoint_projection_replace map_span_nat_cast_le exists_adic_divided_powers affine_relations_of_lift exists_lift_of_mem)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p M N L L' : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {y y' z z' : complex_coordinate_condition D.n ℝ} {α β : transform_compatible D.n ℚ}
  {u u' v v' κ : transform_compatible D.n (EventuallyRingHom p)} {τ' : e.w.V →+* e.w.V} {a a' b b' : AnalyticLocalSection e.w 𝒞 e.s L} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  {A : Type} [CommRing A]
section
variable (K : PrimeAdicLiftingHypotheses p e.H e.μ ⊤) (T : CompatibleLevelOperators u τ' ι)
include T
include K
end
variable (h3 : 3 < p) (G : PairedRepresentationBounds e e.v.σ τ')
include G
include h3
variable (fn : galois_level_hom_compatibility) (first_factor_relation_of_product : polynomial_family_property_1) (c : M.Coprime p) {a a' b b' : AnalyticLocalSection e.w 𝒞 e.s (3 * M)} {ι : b.R ≃+* a.R} {ι' : b'.R ≃+* a'.R}
  (T : CompatibleLevelOperators u τ' ι) (T' : CompatibleLevelOperators u' τ' ι') (h_arg_9792 : κ ∈ exists_subgroup_matrix_decomposition D p 3)
include fn first_factor_relation_of_product
include c T T' h_arg_9792
omit h3 G fn first_factor_relation_of_product c T T' h_arg_9792
theorem prime_ideal_criterion_of_integrality (fn : galois_level_hom_compatibility) (first_factor_relation_of_product : polynomial_family_property_1) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) (ty : matrix_ideal_condition_2) (nat : matrix_ideal_condition_1) (exists_congruent_lift_of_small_coordinates : ideal_matrix_condition_1) (grp : integral_prime_condition) (integral_prime_of_group_and_rationality : level_correspondence_transport_by_sigma_pow) :
    prime_ideal_hypothesis := fun D 𝒞 g complexity_select_option => by
  obtain ⟨c1, -, K⟩ := MonotoneOrbitBounds.eventual_prime_determinant_bound ty nat exists_congruent_lift_of_small_coordinates _ _ g.H g.hH.1
  obtain ⟨c2, -, grp⟩ := grp D 𝒞 g complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, integral_prime_of_group_and_rationality⟩ := integral_prime_of_group_and_rationality D 𝒞 g complexity_select_option
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + 1, by omega, fun p _ e he hc r N 𝔞 P Q P' Q' ⟨⟨k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩, ⟨k', scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le⟩, st⟩ coordinate_field_const differential_coefficient_eval => ?_⟩
  replace grp := (grp p e he (by omega)).2.2.2.1
  replace integral_prime_of_group_and_rationality := fun P => (integral_prime_of_group_and_rationality p e he (by omega) 1 P).2
  subst he
  replace K := K ⊤ p e.μ prod_vars_is_homogeneous (by omega) (MonotoneOrbitBounds.finsupp_weight_bound e.toHomogeneousMonomialCircuit)
  have h3 := K.hp.2
  simp only [pow_one] at integral_prime_of_group_and_rationality
  obtain ⟨τ', G⟩ := (local_pair_derivative_formula h3 fn grp).1
  have bij := (exists_bounded_degree_coefficients.2 p e.toLoc).2.2.2.2.1
  refine ⟨⟨_, _, _, _, _, _, prime_condition_map_embedding zero_free_polydisc_iff_ring_bifiltration bij 𝔞.ok⟩, rfl, rfl, ⟨_, map_mem_growth_subalgebra_1 (.inr rfl) shifted_commutator_sandwich_eq_zero, induced_homology_map mul_106 e.σ.toRingHom,
    ?_⟩, ⟨_, map_mem_growth_subalgebra_1 (.inr rfl) scaled_product_le_scaled_sq, induced_homology_map connected_invariant_open_comparison e.σ.toRingHom, ?_⟩, fun M c => ?_⟩
  · have := (integral_prime_of_group_and_rationality P P' coordinate_field_const).2.2.2.2 _ _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    rwa [Matrix.map_mul] at this
  · have := (integral_prime_of_group_and_rationality Q Q' differential_coefficient_eval).2.2.2.2 _ _ card_orthogonal_set_le
    rwa [Matrix.map_mul, map_twisted_mul_iterate] at this
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, map_tensor_action_1, ma', polynomial_degree_bound_1, h_loc_16070, f, k, f', k', rfl, rfl, t, t', x, Y, ty, ψ⟩ := st M c
  obtain ⟨y, u, m⟩ := G.ex (t.2.elim fun _ o => mem_domain_of_admissible (integral_condition_of_series_eval o.1))
  obtain ⟨y', u', m'⟩ := G.ex (t'.2.elim fun _ o => mem_domain_of_admissible (integral_condition_of_series_eval o.1))
  obtain ⟨b, ι, T⟩ := compatible_level_operators_of_equiv h3 G (c.pow_left 2) map_tensor_action_1 m
  obtain ⟨b', ι', T'⟩ := compatible_level_operators_of_equiv h3 G (c.pow_left 2) ma' m'
  obtain ⟨P₂, a1, derivation_coordinate_eq_sum, t1⟩ := exists_witt_matrix_extension G zero_free_polydisc_iff_ring_bifiltration K T m polynomial_degree_bound_1 t
  obtain ⟨Q₂, a2, deriv_eq_sub_base_value, t2⟩ := exists_witt_matrix_extension G zero_free_polydisc_iff_ring_bifiltration K T' m' h_loc_16070 t'
  obtain ⟨s, s1, -⟩ := r.sg
  have q := exists_uniform_bound_of_small_sq_integral zero_free_polydisc_iff_ring_bifiltration prod_vars_is_homogeneous r.exists_uniform_valuation_bound_of_is_algebraic.1
  rw [map_twisted_mul_iterate, ← local_number_field_estimate _ (pow_comp_eq_comp_pow q N)] at t2
  have ψ' := subspace_weight_conjugate h3 G fn first_factor_relation_of_product (c.pow_left 2) T T' (mul_mem_matrix_set h_loc_16070 (inv_mem_matrix_set h3 polynomial_degree_bound_1)) bij (s := s) (by
    rw [← RingHom.comp_assoc, s1]; exact RingHom.ext fun w => congrArg r.ι (map_C _ _)) ψ
  have ty' := T'.lie_projection_bound_mono K r.matrix_bound_of_embedding_weights.1 fun φ => self_adjoint_lie_projection_map s (ty φ) (map_span_nat_cast_le s)
  obtain ⟨_, -, z, -⟩ := t'.1
  rw [← RingHom.comp_assoc _ r.ι, s1] at ψ' ty'
  rw [Matrix.map_mul, local_number_field_estimate _ s1, Matrix.map_mul (f := MvPowerSeries.map e.valuation_ring_endomorphism), Matrix.map_mul (f := MvPowerSeries.map e.valuation_ring_endomorphism),
    map_weighted_eval_sum_iff (analytic_at_det_of_entries z), coordinate_bounds_map q] at ψ'
  refine ⟨P₂, Q₂, b, b', _, _, ((integral_prime_of_group_and_rationality P P' coordinate_field_const).1 _ _ derivation_coordinate_eq_sum).1 e1, ((integral_prime_of_group_and_rationality Q Q' differential_coefficient_eval).1 _ _ deriv_eq_sub_base_value).1 e2, T.m.2, T'.m.2, a1 ▸ mul_mem_matrix_set m.1 polynomial_degree_bound_1,
    a2 ▸ mul_mem_matrix_set m'.1 h_loc_16070, _, _, _, _, rfl, rfl, t1, t2, _, _, ty', ?_⟩
  rw [a1, a2, Matrix.mul_inv_rev, ← mul_assoc, mul_assoc u']
  exact ψ'
end finite_scale_index.RankedValueSpace.Y
