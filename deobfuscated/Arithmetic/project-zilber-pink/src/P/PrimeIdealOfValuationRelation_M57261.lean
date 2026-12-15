import P.PrimeIdealOfIntegralPolynomials_M73639
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsIntertwiningMatrix_M89441
import P.ExistsRingMapsWithNilpotentImages_M08977
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.PrimeIdealDerivations
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
theorem prime_ideal_of_valuation_relation (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (eval_sum_smul_basis : analytic_polynomial_family_condition_2) (sum_range_double_even_odd : translation_integral_polynomial_condition) (el : polynomial_integrality_principle) (eps : mv_polynomial_integrality_condition_1) (ring_criterion_of_congruent_lifts : prime_integrality_condition_2) (exists_filtered_evaluation : ideal_representation_condition) (nb : valuation_polynomial_hypothesis_2) (span : exists_compatible_power_series_amalgamation) (inc : matrix_criterion_of_field_specialization)
    (period_integrality_of_norm : ideal_matrix_condition) (valuation_criterion_of_auxiliary_bounds : level_family_mul_closed_condition) (adic_lifting_reduction : polynomial_valuation_condition_68) (wei_130 : growth_subalgebra.witt_coordinate_lift_condition) (homogeneous_triple_comparison : polynomial_matrix_condition_1) (norm_lt_one_of_trace_bounds : growth_group_powers_conjugates_and_classes) : ideal_point_of_compatible_ring_homs := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up (
  bounded_coeff_family_transfer (local_ideal_estimate (weighted_basis_reduction inc)) <| bounded_coeff_family_transfer (local_ideal_estimate period_integrality_of_norm) <| bounded_coeff_family_transfer valuation_criterion_of_auxiliary_bounds <| bounded_coeff_family_transfer adic_lifting_reduction <| bounded_coeff_family_transfer (eventual_prime_determinant_bound ⟨exists_bounded_degree_coefficients, eval_sum_smul_basis, sum_range_double_even_odd, el, eps, ring_criterion_of_congruent_lifts, exists_filtered_evaluation, nb, span⟩) <|
    prime_reduction_of_matrix_case fun D _ p _ e _ h3 _ κ _ adic_lifting_reduction _ valuation_criterion_of_auxiliary_bounds _ period_integrality_of_norm _ inc k E₀ r M scaled_observable_family a ha U φ I affine_lie_morphism_of_torsion_fixed n g m f v => by
  obtain ⟨c1, c2, -⟩ := valuation_criterion_of_auxiliary_bounds k E₀ r
  have hs : ∀ g ∈ satisfies_polynomial_system e.H e.μ e.valuation_ring_endomorphism, g ∈ finite_place_sum e k E₀ := fun g m => by
    rcases k.eq_zero_or_pos with rfl | com_109
    · exact c2 g m (.inl fun _ _ => by simp)
    exact (period_integrality_of_norm k ⟨⟨finite_place_sum e k E₀, fun a b => c1 _ a _ b⟩, c2 1 ⟨one_mem _, map_one e.valuation_ring_endomorphism.mapMatrix⟩ (.inr (one_mem _))⟩ (fun _ h => h.1) c2
      (adic_lifting_reduction k E₀ com_109 r)).ge m
  let J : PrimeToLevelData e k := ⟨M, scaled_observable_family, a, ha, U, φ, I, affine_lie_morphism_of_torsion_fixed, n⟩
  refine κ.mem_of_iterate_smul_relation r J f fun z s ⟨α, E, al, on⟩ => ?_
  obtain ⟨ε, u, a1, a2, G, b, d1, d2⟩ := κ.definable_coordinate_bounds r (intertwining_or_congruence_of_theta al) on
  have P := κ.coordinate_weight.2.1
  have i : integral_transform_condition e.H ε := inc _ ε (by
    have := P.2
    exact IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)) a1 ℂ (e.w.V.subtype.comp e.ι) (by
    have γ : growth_subalgebra.PairedRepresentationBounds e.H ℂ := e.hH.1.g_of_lefschetz_and_symmetric_operators le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
    obtain ⟨F, t, ht, f, rfl⟩ := r.1
    obtain ⟨⟨j, h⟩, q, -⟩ := al
    obtain ⟨g₁, m₁, e₁⟩ := B.exists_intertwining_matrix norm_lt_one_of_trace_bounds e (B.mem_fixed_span_iff.1 (B.grid_mem_of_congruence h3 wei_130 homogeneous_triple_comparison (skew_adjoint_mem_fiber h) (q := ⟨⟨3, Nat.prime_three⟩, h3.ne⟩) (j := 1)
      one_lt_two fun i j => by
        rw [pow_one, ← endpoint_order_one]
        exact matrix_congruent_of_equiv e.matrix_specialization_of_nonzero_coord.1 q i j ⟨⟨3, Nat.prime_three⟩, fun c => e.add_le_mul_add_div (Eq.dvd (Eq.symm c))⟩)) on
    obtain ⟨g₀, m₀, e₀⟩ := f.split_frame_polynomial_bound _ a ha _ _ E on
    obtain ⟨h₀, n₀, -, f₀⟩ := γ.exists_right_inverse_mem m₀
    obtain ⟨h₁, n₁, f₁, -⟩ := γ.exists_right_inverse_mem m₁
    have : bounded_weighted_family_estimate e ε * g₁ = t * h₀ := mul_right_cancel_of_evaluation on (by
      rw [Matrix.mul_assoc, ← e₁, ← Matrix.mul_assoc, u, e₀, Matrix.mul_assoc, ← Matrix.mul_assoc h₀, f₀, Matrix.one_mul])
    change bounded_weighted_family_estimate e ε ∈ _
    rw [← mul_one (bounded_weighted_family_estimate e ε), ← f₁, ← mul_assoc, this]
    exact mul_mem (mul_mem (growth_subalgebra.mem_group_of_mem_torus ht) n₀) n₁)
  obtain ⟨V, I', π, t, -⟩ := κ.exists_intertwining_endomorphism J
  obtain ⟨y, ⟨mixed_anticommutator_eq_scaled_delta, y2⟩, -⟩ := t.un _ _ z G _ _ P κ.affine_lie_morphism_of_torsion_fixed b i a2 weight_matrix_splits_filtration d1
  obtain ⟨x, ⟨x1, deformed_anticommutator⟩, -⟩ := t.un _ _ z G _ _ P κ.affine_lie_morphism_of_torsion_fixed b (map_mem_chart I.fr.1 z) (induced_homology_map I.fr.2.1 z) (weight_splitting_map z I.ok.2.2) d2
  obtain ⟨g', m', c⟩ := t.tr _ y x P κ.coordinate_weight.2.2.1.isPrime (mixed_anticommutator_eq_scaled_delta.trans x1.symm)
  rw [← t.hm.1.sec_103, mixed_anticommutator_eq_scaled_delta, show z.comp J.U.j = _ from s] at c
  refine κ.addition_formula_derivatives (J := J) r m (hs _ (matrix_lift_mul (inv_mem_polynomial_system κ.g_of_lefschetz_and_symmetric_operators m) m')) ⟨s, α, E, ε, intertwining_or_congruence_of_theta al, on, u, ?_⟩ f v
  rw [mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (valuation_transform_top κ.g_of_lefschetz_and_symmetric_operators m))]
  exact valuation_endomorphism_trans (valuation_endomorphism_condition_symm deformed_anticommutator) (valuation_endomorphism_trans c (valuation_condition_mul_left g' y2)))
end finite_scale_index.period_coordinate_list.PrimeIdealDerivations
