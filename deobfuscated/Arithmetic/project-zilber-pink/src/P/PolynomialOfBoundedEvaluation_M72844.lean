import P.ExistsChartForParameterFiber_M99017
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M23218
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open Matrix Complex
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples toR PlaceSpecialization coefficient_norm_estimate nondegenerate_matrix_conditions_hold finite_type_of_open_fiber_point number_field_evaluation_estimate)
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation ThetaLevelHypotheses isi_100 valuative_differential_condition)
open analytic_on_complex_ball (sum_100 local_parameter)
open analytic_on_complex_ball.Y (grw transform_compact_domain symplectic_transform_formula action_iff_mul_action recursive_weight_bound)
open analytic_on_complex_ball.P (local_parameter_action_1)
open R (real_linear_combination coordinate_map_eq_sum)
open H (weighted_projectors_mul_inverse upper_half_plane_quadruple G complex_line_coefficient coordinate_matrix_linear_map_2 inner_product_bound_pos_2 inner_product_bound_le_one)
open N (real_pair_transform_condition)
open is_adjoint_weight_basis.PolynomialRelations_8 (filtered_section_one_iff algebraic_adjoin_of_dimension_gap)
open scoped N.monodromy_comparison_condition
variable {D : IsHypersurfacePresentation} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → upper_half_plane_relation g ℚ} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {x y : complex_coordinate_condition D.n ℝ} {𝒥 f : complex_coordinate_condition D.n ℝ → ℂ}
  {Γ : Subgroup (matrix_transformation_group D.n)} {S : Matrix (power_series_order_ideal g) (Fin g) ℝ}
variable (h : IterateGrowthBounds D 1 r τ B q)
include h
variable (exists_rational_intertwiner_of_weight_vanishing : EvenAutomorphicFunctionConditions D 1 τ p b 𝒥)
include exists_rational_intertwiner_of_weight_vanishing
omit h exists_rational_intertwiner_of_weight_vanishing
theorem polynomial_of_bounded_evaluation (bounded_aeval_int : PolynomialMethods.FiniteVariableFamily.absolute_value_hypothesis) (pow_100 : PolynomialMethods.FiniteVariableFamily.valuation_reduction_principle) (lw : PolynomialMethods.FiniteVariableFamily.smoothness_condition) (red : valuation_reduction_principle) (sg : analytic_differentiability_condition_2) (up : multivariate_polynomial_substitution_condition) : polynomial_specialization_hypothesis_2 := fun g => (lw g).projective_point_condition_mono fun M₀ =>
    And.imp_right fun lv M M0 d D r τ B q p b 𝒥 s h exists_rational_intertwiner_of_weight_vanishing => ⟨fun N n P => (lv _ (Nat.mul_pos M0 n) (d.mul_right N)).elim fun _ L =>
      exists_uniform_congruence_of_span h exists_rational_intertwiner_of_weight_vanishing L, fun Γ Y k f L hf => by
  obtain ⟨𝒯, L₀⟩ := lv M M0 d
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := period_map_equivariant up s h one_pos
  obtain ⟨R, -, hR⟩ := factorial_cardinality_bound (signed_level_realization_mul L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using exists_chart_for_parameter_fiber h exists_rational_intertwiner_of_weight_vanishing L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.norm_kronecker_eq_mul 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (transform_compact_domain weighted_projectors_mul_inverse (algebraic_adjoin_of_dimension_gap z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, com_109⟩ := exists_uniform_matrix_bounds L₀
  obtain ⟨C₀, c1, e⟩ := exists_rational_intertwiner_of_weight_vanishing.isi_100
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, lift_compatibility_of_intertwining⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ lift_compatibility_of_intertwining
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, analytic_complexity_bound⟩ := u _ d3.2
  have shifted_commutator_sandwich_eq_zero := (s2 (transform_compact_domain weighted_projectors_mul_inverse (algebraic_adjoin_of_dimension_gap d2) a) (arithmeticAction_1 δ (arithmeticAction_1 γ y)) ⟨t, t0, arithmeticAction_1 δ x, Set.mem_image_of_mem _ a2, (analytic_on_complex_ball.Y.linear_combination_equivariant weighted_projectors_mul_inverse (algebraic_adjoin_of_dimension_gap d2) a _).symm.subst
    (motive := fun Z => D.PeriodUniformization Z _ _) (analytic_on_complex_ball.Y.period_uniformization_of_local_parameter weighted_projectors_mul_inverse (algebraic_adjoin_of_dimension_gap d2) a _ (a.exists_finite_valuation_cover_2.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have mul_106 := (com_109 _ (germ_mem_adjoin ε' (rat_cast_single_one h m))).1 _ (s1 (transform_compact_domain weighted_projectors_mul_inverse (algebraic_adjoin_of_dimension_gap d2) a))
  rw [← analytic_on_complex_ball.P.matrix_mul_action_eq_comp_apply, is_adjoint_weight_basis.PolynomialRelations_8.weighted_value_action_invariant H.common_zero_iff_of_span_eq (L.1 d3.1) m ((filtered_section_one_iff.1 hf).2 _ d3.1 _ m), analytic_complexity_bound y m, H.norm_sq_eq_step_sum] at shifted_commutator_sandwich_eq_zero
  rw [weighted_theta_norm_invariant L₀ _ (rat_cast_single_one h m)] at mul_106
  generalize configuration_permutation_subgroup (SiegelGeometry.arithmeticAction_1 ε'.1 (τ y)) (S (transform_compact_domain weighted_projectors_mul_inverse (algebraic_adjoin_of_dimension_gap d2) a)) = w at shifted_commutator_sandwich_eq_zero mul_106
  haveI : Nonempty (SiegelGeometry.FiniteRelationWitnesses g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have symmetric_shear_conjugation := inner_product_bound_pos_2 m
  have n0 := (rat_cast_single_one h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (compare_scaled_points (number_field_evaluation_estimate M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos symmetric_shear_conjugation (p * k))
  calc _ = ‖f y‖ ^ 2 * sum_100 D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * sum_100 D y ^ (p * k) * (exists_fixed_tripotent_of_idempotent M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * sum_100 D y ^ (p * k) * w ^ (b * k) * (exists_fixed_tripotent_of_idempotent M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (exists_fixed_tripotent_of_idempotent M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right shifted_commutator_sandwich_eq_zero (by rw [exists_fixed_tripotent_of_idempotent]; positivity)
    _ = |C'| * ‖number_field_evaluation_estimate M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [exists_fixed_tripotent_of_idempotent]; ring
    _ = _ := by rw [← e y (eventual_integrality_after_extension m)]; ring⟩
end finite_scale_index.polynomial_differentiation_condition_1.U
