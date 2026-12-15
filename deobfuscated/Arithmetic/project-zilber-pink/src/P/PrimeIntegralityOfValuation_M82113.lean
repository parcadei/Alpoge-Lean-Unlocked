import P.DistLeOfRareResidueError_M15574
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.WeightedPullbackIntertwining_M31634
import P.PrimeIntegralCondition_M23623
import P.IdealCondition_M32157
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.A
open Matrix IsHypersurfacePresentation K
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses GermExpressionBound admissible_real_coordinates AnalyticLocalSection)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p d : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {P Q T : WittCoordinateLift e} {y y' : complex_coordinate_condition D.n ℝ} {α : transform_compatible D.n ℚ}
  {a a' η : transform_compatible D.n (EventuallyRingHom p)} {c c' : AnalyticLocalSection e.w C e.s 3} {h h' : transform_compatible e.s.N ℂ}
variable (h3 : 3 < p)
include h3
omit h3
theorem prime_integrality_of_valuation (grp : integral_prime_condition) (exists_integral_intertwiner_1 : weighted_pullback_intertwining) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (exists_polynomial_split_frame : polynomial_valuation_condition_13) (ring_criterion_of_congruent_lifts : prime_integrality_condition_2) (fb : ideal_condition) (exists_adjoint_orbit_coordinates : growth_subalgebra.integral_membership_and_utk_decomposition) : prime_integral_condition := fun D C g complexity_select_option => by
  obtain ⟨c1, -, grp⟩ := grp D C g complexity_select_option
  obtain ⟨c2, -, exists_integral_intertwiner_1⟩ := exists_integral_intertwiner_1 D C g complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, ring_criterion_of_congruent_lifts⟩ := ring_criterion_of_congruent_lifts D C g complexity_select_option
  obtain ⟨integer_ring_criterion_of_saturation, -, fb⟩ := fb _ _ g.H g.hH.1
  obtain ⟨curve_point_bound_of_auxiliary_bounds, -, exists_adjoint_orbit_coordinates⟩ := exists_adjoint_orbit_coordinates _ _ g.H g.hH.1
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + 3, by omega, fun p _ e he hc => ?_⟩
  obtain ⟨extend_with_witnesses, G2, assemble_complex_blocks, -⟩ := grp p e he (by omega)
  replace exists_integral_intertwiner_1 := exists_integral_intertwiner_1 p e he (by omega)
  replace ring_criterion_of_congruent_lifts := ring_criterion_of_congruent_lifts p e he (by omega)
  subst he
  have h3 : 3 < p := by omega
  have n := translated_norm_of_decomposition assemble_complex_blocks
  refine ⟨fun P o => ?_, fun P Q => ⟨equivalence_symm, fun r => ⟨compatible_valuation_family_symm h3 r, fun T t => t.elim (combine_submodule_power_bounds h3 r) fun t => ?_,
    fun η => compatible_valuation_factors h3 n r⟩⟩, fun P c x h u => ⟨fun η g => ?_, fun Q c' x' h' r v => ?_, fun x' t => exists_compatible_etale_solution_1 h3 u (valuation_sub_lt_one_iff.1 t),
      fun Q => eq_of_common_etale_solution h3 u, fun η g c' x' h' v => ?_⟩⟩
  · obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
    obtain ⟨c, m, x, E, w⟩ := local_orbit_comparison (u.compatible_lift_of_unit_eval o.1)
    obtain ⟨F, v⟩ := exists_equal_theta_data (P := (⟨y, a, (1 : transform_compatible e.s.N ℂ) * E⟩ : WittCoordinateLift e)) u
    have t := etale_solution_of_power_series m v k w
    refine ⟨matrix_reduction_of_height_bounds u u k (local_pair_relation.exists_root_reflection_matrix (u.compatible_lift_of_unit_eval o.1)), ⟨F, c, x, t⟩, ?_, fun η => eq_one_of_compatible_valuations h3 n o⟩
    obtain ⟨x', mem_succ_of_bounded_iteration⟩ := exists_etale_polynomial_map exists_bounded_degree_coefficients exists_polynomial_split_frame e.toLoc c.t ⟨c.aeval_mem_span_of_quotient_span, c.tendsto_of_completion_fixed⟩ c.exists_unique_adic_variable_lift x
    obtain ⟨Q, ⟨_, _, s, s', j, r⟩, t'⟩ := exists_compatible_etale_solution_1 h3 t mem_succ_of_bounded_iteration ((1 : transform_compatible e.s.N e.K).map e.K.subtype)
    obtain ⟨⟨φ, l⟩, ok⟩ := ring_criterion_of_congruent_lifts 3 c m
    obtain ⟨-, exists_uniform_valuation_bound_of_is_algebraic, -, affine_lie_morphism_of_torsion_fixed, -⟩ := exists_bounded_degree_coefficients.2 p e.toLoc
    obtain ⟨⟨G, f, -⟩, wn⟩ := fb ⊤ p e.μ prod_vars_is_homogeneous (by omega) (finsupp_weight_bound _) _ _ _ (ok φ l).1 _ e.valuation_ring_endomorphism x' exists_uniform_valuation_bound_of_is_algebraic affine_lie_morphism_of_torsion_fixed
    obtain ⟨g, ⟨⟨i, -⟩, -⟩, rfl⟩ := (wn G f).1
    refine ⟨Q, (p : e.K) • ((bounded_bilinear_relation_complexity p e.H e.μ e.W * g).map e.W.subtype)⁻¹, matrix_reduction_of_height_bounds (matrix_relation_of_eq s :) (matrix_relation_of_eq s') j r, one_mem _, c, x', t', φ, _, l,
      f, ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, smul_mul_assoc, nonsing_inv_mul]
    rw [← isUnit_iff_isUnit_det, Matrix.map_mul, bounded_bilinear_relation_complexity, diagonal_map (map_zero _)]
    refine .mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => ?_)) (i.map e.W.subtype.mapMatrix)
    rw [map_pow, map_natCast, ← e.hϖ]
    exact e.ϖ.isUnit.pow _
  · obtain ⟨_, _, s, s', j, r⟩ := r
    exact ⟨_, _, s, eq_trans_1 (equivalence_symm t) s', j, r⟩
  · obtain ⟨y, a, E, w, k, o⟩ := exists_data_of_etale_solution u
    exact exists_etale_solution_of_det_transform h3 n u.1 (congruent_factor_compatibility w η) (mul_mem_fiber_index k.1 (G2 g)) o
  · obtain ⟨x'', h'', s, t⟩ := exists_independent_etale_solution h3 u r v
    exact ⟨x'', h'', s, valuation_sub_lt_one_iff.2 t⟩
  obtain ⟨y, a, E, w, k, o⟩ := exists_data_of_etale_solution u
  obtain ⟨y', a', E', w', k', o'⟩ := exists_data_of_etale_solution v
  obtain ⟨d, cd, α, hk, (rfl : y' = trdeg_of_independent_coordinate_polynomials α y), (rfl : a' = skew_adjoint_of_hermitian_contraction p α * (a * η)), f⟩ := eq_trans_1 (equivalence_symm (congruent_factor_compatibility w η)) w'
  obtain ⟨j, -, fl, t⟩ := bounded_correspondence_mul h3 u.1 v.1 cd hk o o'
  have coordinate_evaluation_condition : ∀ k ∈ exists_subgroup_matrix_decomposition D p 3, k ∈ e.eventual_transform_set := fun k u => ⟨1, 1, k, u, orbit_approximation_even_scale, by rw [endpoint_order_one, one_mul],
    fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [transform_single_one, Matrix.mul_one, Matrix.one_mul]⟩⟩
  have I := (extend_with_witnesses e.eventual_transform_set (.inl (.inr rfl))).2
  have s := (I _ (coordinate_evaluation_condition a k)).2.2 η g
  obtain ⟨d₀, α₀, κ, k₀, hk₀, f₀, split_frame_polynomial_bound⟩ := (I _ (coordinate_evaluation_condition _ k')).2.2 _ (I _ s).2.1
  rw [mul_assoc, mul_inv_of_mem_fiber h3 (G2 s), mul_one] at f₀
  obtain ⟨g₁, m₁, e₁⟩ := split_frame_polynomial_bound c u.1 x y E o
  obtain ⟨g₂, m₂, e₂⟩ := exists_integral_intertwiner_1 _ _ (weighted_pullback_comp (exists_left_inverse_pullback hk₀) hk) (by rwa [local_matrix_map_mul, f₀, ← mul_assoc, pullback_factor_inv_mul hk₀, one_mul]) c u.1 x y E o
  obtain ⟨g₃, m₃, rfl⟩ := e.integral_matrix_bound_data.split_frame_polynomial_bound 3 3 c u.1 c' v.1 _ _ _ _ _ _ o o'
  refine ⟨j.map e.w.V.subtype, (exists_adjoint_orbit_coordinates ⊤ ℂ e.w.V (affine_relations_of_lt_prime e.toLoc (by omega)) _ ?_).1 fun i i' => (j i i').2, fun i i' l => ?_,
    mul_right_cancel_of_evaluation o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [t, Matrix.mul_assoc])))⟩
  · rw [mul_right_cancel_of_evaluation o (t.symm.trans (show _ = g₃ * (g₁ * g₂) * E by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← e₂, ← Matrix.mul_assoc g₁, ← e₁, Matrix.mul_assoc, ← matrix_lift_mul_2,
        ← mul_assoc, mul_inv_eq_one_of_weighted_pullback hk₀, one_mul]))]
    exact mul_mem m₃ (mul_mem m₁ m₂)
  · have := e.hH.2.2 i
    have := e.hH.2.2 i'
    exact (congrArg e.w.V.subtype (fl i i' (Fin.lt_def.2 (by omega)))).trans (map_zero _)
end finite_scale_index.RankedValueSpace.A
