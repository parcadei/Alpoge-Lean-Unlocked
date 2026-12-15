import P.ThetaLevelHypotheses_M96345
import P.OrbitApproximationEvenScale_M53254
import P.IsIntegralOfPrimeLocalTests_M83796
import P.FieldRangeLeOfRatiosGenerate_M49056
import P.ArithmeticAction_M89826
import P.ConjugateProjectorIntertwining_M42012
import P.OrthogonalMatrixSplitting_M54230

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.characters_agree_on_domain
open finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators Matrix

theorem bounded_polynomial_field_transfer (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (dyadic_quadratic_valuation_bound : holds_after_finite_extension.uniform_valuative_condition) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4)
    (polynomial_elimination_of_local_criteria : F.polynomial_elimination_condition_11) (homogeneous_relation_of_graded_vanishing : finite_scale_index.admissible_weight.residue_condition_at_prime) (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) (wo : holds_after_finite_extension.analytic_regularity_3) (wz : fib_100.analytic_mv_polynomial_condition) (analytic_comparison_of_trace : fib_100.analytic_condition_on_polynomials) (sl : analytic_on_complex_ball.analytic_matrix_hypothesis) (du : F.differentiability_continuity_condition_3)
    (reindex_sigma_of_admissible : RationalBoxApproximation.paired_indices_of_signed_level_realization) (zero_free_polydisc_iff_ring_bifiltration : RationalBoxApproximation.analytic_differential_condition_15) (pc : fib_100.joint_weight_filtration) (hk : fib_100.siegel_uniformization_of_galois_compatibility) : integer_exponent_data.G.IrreducibleChartCriterion :=
  ⟨hc, ce, cn, matrix_reduction_of_auxiliary_bounds, dyadic_quadratic_valuation_bound, count_le_succ_height_mul_pi, lie_compatible_arithmetic_action, polynomial_continuity_condition_holds_1, polynomial_elimination_of_local_criteria, homogeneous_relation_of_graded_vanishing, a2, wo, wz, analytic_comparison_of_trace, sl, du, reindex_sigma_of_admissible, zero_free_polydisc_iff_ring_bifiltration, pc, hk⟩
theorem prime_minpoly_of_valuation (c : analytic_matrix_data.splitting_analytic_polynomial_bound) (h : ∀ S, integral_matrix_polynomial_bound.even_theta_integrality S) : matrix_coordinate_polynomial.prime_minpoly_condition_2 := fun D C => by
  classical
  obtain ⟨S, rfl⟩ : ∃ S : DerivationEmbeddingInvariance, S.C D = C := ⟨⟨Function.update (fun D => (c D).some) D C⟩, by simp⟩
  obtain ⟨N, is_compatible_lie_extension, a⟩ := h S D D
  exact ⟨N, is_compatible_lie_extension, fun p hp nd V _ lt => (a p hp nd ⟨V, lt⟩).2.1⟩
theorem scaled_measure_valuation_bound (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : F.polynomial_elimination_condition_11) (S : DerivationEmbeddingInvariance) : scaled_measure_family.exists_cartier_lift_of_even_theta_relations S := fun D c 𝔱 T o m b is => by
  have le : D.subobject_of_weighted_submodule c ≤ 𝔱 := sInf_le b.1.2
  have cm : D.complex_matrix_function_condition c := ⟨b.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, a', hb, rfl⟩; exact (b.2.1 a).1 (le ha) a' (le hb))⟩
  obtain ⟨a, e, h, -⟩ := is.exists_veronese_factorization
  obtain ⟨s, h⟩ := h (o.sec c)
  have t : integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (D := D) (D' := D) 1 c = c := by rw [integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
  rw [(o.sc c b.1.1).1, t] at h
  by_cases z : ∀ i, T.ev (o.sec c) (m.z i) = 0
  · exact ⟨_, (o.sc c b.1.1).1, fun i => z i ▸ zero_mem _⟩
  obtain ⟨i, n⟩ := not_forall.1 z
  refine ⟨(Units.mk0 _ n)⁻¹ • o.sec c, ((o.im.2 _ _).2 ⟨_, rfl⟩).symm.trans (o.sc c b.1.1).1, fun l => ?_⟩
  have := m.map_zeta_ratio_inv_action l (Units.mk0 _ n)⁻¹ (o.sec c)
  simp only [pow_one, Units.val_inv_eq_inv_val, Units.val_mk0] at this
  rw [this, inv_mul_eq_div, h l, h i, mul_div_mul_left _ _ (left_ne_zero_of_mul (h i ▸ n)), ← Finset.prod_div_distrib]
  exact prod_mem fun j _ => finite_scale_index.fib_100.int_102.theta_ratio_algebraic weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria _ three_pos dvd_rfl cm _ _

end finite_scale_index.ValuationLinearAlgebra.characters_agree_on_domain
