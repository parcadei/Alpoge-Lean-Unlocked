import P.FieldRangeLeOfRatiosGenerate_M97992
import P.AssembleCoefficientData_M90647

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.extended_lie_algebra
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField
open valuation_matrix_subring (OrderedFamilyIso)
open Subring (inclusion)
theorem complexity_bound_mono_1 {σ B : Type} [CommRing B] {ρ : σ → B} {a : B} {R R'} (h : PolynomialMethods.C.HasComplexityBound R ρ a) (l : R ≤ R') : PolynomialMethods.C.HasComplexityBound R' ρ a :=
  h.imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).trans (Int.ofNat_le.2 l)⟩, p.2⟩
theorem finite_presentation_mono {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s K N R R'} {a : IntegerRingDomain C s K N} (h : PolynomialMethods.C.FiniteMatrixPresentation R a) (l : R ≤ R') : PolynomialMethods.C.FiniteMatrixPresentation R' a :=
  let ⟨n, υ, ζ, p, q, u, v, w⟩ := h
  ⟨n, υ, ζ, ⟨p.1.trans l, p.2.1, PolynomialMethods.K.P.expression_bound_condition_mono p.2.2 l⟩, ⟨PolynomialMethods.AckermannBounds_1.is_dependent_over_set_mono_1 q.1 l, q.2⟩, complexity_bound_mono_1 u l, fun i => complexity_bound_mono_1 (v i) l,
    fun b => ⟨(w b).1, fun i => complexity_bound_mono_1 ((w b).2.1 i) l, fun i => complexity_bound_mono_1 ((w b).2.2 i) l⟩⟩
theorem theta_bound_of_curve_estimates {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (c1 : exists_dvd_of_box_dimension) (c2 : card_common_zeros_le_of_not_dvd) (curve_point_vanishing_of_fiber_hypotheses : vanishing_of_many_curve_points_2) (integer_ring_criterion_of_saturation : exists_small_kernel_vector_3) (curve_point_bound_of_auxiliary_bounds : curve_point_bound_3) (valuation_extension_of_approximation : degree_bound_of_mem_box_1) (polynomial_reduction_of_finite_count : exists_small_irreducible_factor_set_1) (polynomial_criterion_of_valuation_bounds : curve_critical_locus_bound)
    (polynomial_elimination_of_local_criteria : polynomial_elimination_condition_11) (inj : IntegralValuations.ratio_data_of_finite_fiber_images) (admissible_polynomial_family_estimate : PolynomialMethods.C.exists_finite_orbit_cover_with_presentations) (admissible_weight_valuation_bound_1 : PolynomialMethods.M.assemble_coefficient_data (fun R => ℱ (ℱ R)) S) : PolynomialMethods.M.even_theta_parameter_criterion (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := fun D 𝔱 T o m x R exists_common_pullback_ring z₀ xs ε li => by
  obtain ⟨s, l, H, μ, N₀, K, W, sh, sz, h1, h2, A, g, transcendence_basis_specialization_step, h⟩ := admissible_weight_valuation_bound_1 D 𝔱 T o m x R exists_common_pullback_ring z₀ xs ε li
  obtain ⟨𝒢, ok, G, pr⟩ := admissible_polynomial_family_estimate _ _ _ _ W _ H _ A _ sz.2.2.2 g
  refine ⟨s, l, H, μ, N₀, K, 𝒢, sh, ⟨PolynomialMethods.M.projective_field_condition_mono_1 sz.1 (pol_113.homogeneous_relation_matrix 2), sz.2.1.trans (pol_113.homogeneous_relation_matrix 2), sz.2.2.1.trans (PolynomialMethods.M.valuation_interval_bound (pol_113.homogeneous_relation_matrix 2)),
    fun a k => finite_presentation_mono (pr a k) (pol_113.homogeneous_relation_matrix 2)⟩, A.fin.2.2.1, h1, h2, G, fun p hp n v r m₀ δ exists_uniform_exponent_for_matrix_coefficients => ⟨W.local_section_set v, ?_⟩⟩
  have h := h p hp.out n v r m₀ δ exists_uniform_exponent_for_matrix_coefficients
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩ := c1 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨evr_100, blm_100, def_100, par_102⟩ := c2 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨d1, d2, d3, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc⟩ := curve_point_vanishing_of_fiber_hypotheses _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨e1, e2, spe_100⟩ := integer_ring_criterion_of_saturation _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨f1, f2⟩ := polynomial_elimination_of_local_criteria _ _ _ _ W _ H _ A p v h T o m _ _ _ _ transcendence_basis_specialization_step ε.symm.surjective exists_uniform_exponent_for_matrix_coefficients.weighted_monomial_mem.dense.1 fun y I τ c i =>
    ((inj T m _ p exists_uniform_exponent_for_matrix_coefficients.bounded_separating_coordinates.g_of_lefschetz_and_symmetric_operators y).2 I τ c ⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩).1
  exact { prime_degree_bounds_map_cast_int_matrix := f1, exp := f2, all := a1, dom := a2, norm_kronecker_eq_mul := a3, adic_lifting_of_twisted_difference := le_one_sub_inv_mul, split_frame_polynomial_bound := iterate_two_pow_le_ack, sg := iterate_ack_le_higher_ack, ring_family_condition := a7, loc := evr_100, analytic_matrix_criterion_1 := blm_100, of_frobenius_congruence := def_100, eta := par_102
          cover := d1, fin := d2, exists_pullback_evaluation := d3, up := analytic_complexity_bound, meet := valuation_bound_of_zero_free_polydisc, exists_finite_valuation_neighborhood := e1, aeval_option_map_eq_zero_iff := e2, analytic_at_orbit_coordinates := spe_100
          fn := curve_point_bound_of_auxiliary_bounds _ _ _ _ W _ H _ A p v h 𝒢 ok, tg := valuation_extension_of_approximation _ _ _ _ W _ H _ A p v h 𝒢 ok
          specialization_norm_condition := polynomial_reduction_of_finite_count _ _ _ _ W _ H _ A p v h _ _ _ _ exists_uniform_exponent_for_matrix_coefficients.weighted_monomial_mem.norm_kronecker_eq_mul, exists_uniform_chart_extension := polynomial_criterion_of_valuation_bounds _ _ _ _ W _ H _ A p v h T o m _ transcendence_basis_specialization_step }
end finite_scale_index.extended_lie_algebra
namespace finite_scale_index.scaled_measure_family
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.integral_matrix_polynomial_bound finite_scale_index.ValuationLinearAlgebra
theorem theta_comparison_of_graded_generators {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (partial_derivative_relations : repeated_block_matrix) (coordinate_extensionality : PolynomialMethods.M.analytic_integrality_condition ℱ S) (definable_vector_combination : PolynomialMethods.M.unit_valuation_locus_realization ℱ S) (sp : PolynomialMethods.M.even_theta_condition ℱ S) (paired_splitting_comparison : PolynomialMethods.M.theta_transform_condition ℱ S) (pro_100 : PolynomialMethods.M.even_theta_parameter_criterion ℱ S) (phi : PolynomialMethods.M.even_theta_relations_compatibility ℱ S) :
    PolynomialMethods.M.uniform_valuative_condition (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S fun b 𝒢 => ∀ g ∈ 𝒢, PolynomialMethods.C.FiniteMatrixPresentation b g := fun D c 𝔱 m₀ R exists_common_pullback_ring h₀ _ => by
  have := pol_113.exi_103 exists_common_pullback_ring.1.1
  obtain ⟨T, o, m, z₀, wt, ε, a, ha⟩ := coordinate_extensionality D 3 R exists_common_pullback_ring.1 PolynomialMethods.M.arithmetic_family_of_base
  obtain ⟨x, rfl, xs⟩ := (definable_vector_combination D _ 3 T o m _ z₀).1 c (partial_derivative_relations D c 𝔱 exists_common_pullback_ring.2.1).1 (PolynomialMethods.M.weight_condition_mono exists_common_pullback_ring.2.2.1)
  obtain ⟨r, _, r1, r2, h1⟩ := sp D 𝔱 T o m x _ exists_common_pullback_ring.up z₀.up xs m₀ h₀ (by omega)
  have h3 := paired_splitting_comparison D _ 𝔱 3 T o m _ exists_common_pullback_ring.up z₀ rfl
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, sh, ⟨s1, _, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7, h2⟩ := pro_100 D 𝔱 T o m x (ℱ (ℱ (ℱ (ℱ R)))) exists_common_pullback_ring.up z₀.up xs.up ε ⟨wt, a, ha⟩
  have h4 := phi D 𝔱 T o m x _ exists_common_pullback_ring.up z₀.up xs.up ε ⟨wt, a, ha⟩ s l H μ N₀ K 𝒢 sh s1
  have := pol_113.mul R (a := 3) (c := m₀)
  replace iterate_two_pow_le_ack := (Nat.dvd_factorial (by have := r1.pos; positivity) (pol_113.mul (ℱ (ℱ (ℱ R))) (a := 3 * m₀) (c := r))).trans iterate_two_pow_le_ack
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, sh, PolynomialMethods.M.projective_field_condition_mono_1 s1, r1, r2, le_one_sub_inv_mul, iterate_two_pow_le_ack, by omega, mul_vec_eq_zero_of_det_ne_zero.trans PolynomialMethods.M.valuation_interval_bound, fun g k => extended_lie_algebra.finite_presentation_mono (determinant_product_equations_of_pos g k) (by omega), a7,
    fun p hp _ v => ?_⟩
  have n : (True ∧ (ℱ (ℱ R)) < p) ∧ ¬ p ∣ N₀ ∧ (ℱ (ℱ (ℱ (ℱ (ℱ (ℱ R)))))) < p := ⟨⟨trivial, by omega⟩, Nat.not_dvd_of_pos_of_lt le_one_sub_inv_mul (by omega), by omega⟩
  replace h1 := PolynomialMethods.M.subgroup_coefficients_at_large_prime h1 hp.out v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, exists_ring_maps_with_nilpotent_images⟩ := h1.2 fun a ha => k a (iterate_ack_le_higher_ack (PolynomialMethods.M.valuation_interval_bound (by omega) ha))
  refine ⟨_, s2, fun cartier_operator_of_perfect_field => ?_⟩
  obtain ⟨j, A, e⟩ := s2.prime_power_move_estimate.2.2.1
  have g : CartierFiltrationConditions (S.C D) 𝔱 o m x v K r m₀ δ := ⟨k, cartier_operator_of_perfect_field, ⟨(hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 ((d.mul_left _).trans iterate_two_pow_le_ack)).symm,
    (hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 (((d.mul_left 3).mul_right _).trans iterate_two_pow_le_ack)).symm⟩, s2, exists_ring_maps_with_nilpotent_images,
    h3 p hp.out n.1.2 v.V v.lt v.lt (fun a ha => k a (iterate_ack_le_higher_ack (PolynomialMethods.M.valuation_interval_bound (by omega) ha))) δ ⟨s2.prime_power_move_estimate.1, s2.prime_power_move_estimate.2.1,
      ⟨j, of fun i i' => m₀ * A i i', e.trans (by ext; simp [mul_assoc])⟩, s2.prime_power_move_estimate.2.2.2⟩⟩
  obtain ⟨𝒜, F⟩ := h2 p n.2.1 v r m₀ δ g
  obtain ⟨Φ, G⟩ := h4 p n.2.2 v r m₀ δ g 𝒜 F
  exact ⟨𝒜, Φ, cover_estimates_of_valuation F G⟩
end finite_scale_index.scaled_measure_family
