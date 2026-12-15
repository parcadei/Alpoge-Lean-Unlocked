import P.DifferenceEqSumSelfPairings_M98672
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.H
open Matrix Complex Filter Topology
open W (isi_100 bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds ThetaLevelHypotheses)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter smooth_continuity_condition_2 differential_height_family_condition has_normalized_inverse_data SeparatingPolynomialData)
open N (ProductFieldAutomorphism real_pair_transform_condition)
open N.AnalyticDerivatives (theta_conjugation_relation local_section_family_1 analytic_at_subalgebra analytic_germ_iff_analytic_at)
open analytic_on_complex_ball.Y (transform_point chosen_value_spec eventually_analytic_orbit_relation symplectic_transform_formula action_iff_mul_action product_automorphism_of_coordinates exponential_coordinate_norm_bound e_two_zero automorphy_factor_mem_ring eq_mul_vec_of_real_pair analytic_chart_pullback recursive_weight_bound)
open analytic_on_complex_ball.P (valuation_subring_coordinate_criterion local_parameter_action_1 exists_bounded_polynomial_coefficients)
open U
open scoped N.monodromy_comparison_condition
open analytic_on_complex_ball.P (exists_computable_bound coefficient_bound_of_algebraic_independence E annihilator_estimate_of_mem negated_matrix_parameter_bound block_coordinates_eq_real projections_of_pos_eigenvector)
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ}
variable (hy : y ∈ D.X)
include hy
variable {a : D.CompactDomainData} {c : complex_coordinate_condition a.m ℝ}
omit hy
theorem finite_differential_property_2 : half_plane_holomorphic_orbit_lift := fun n => ⟨2048 * (n + 1) ^ 4, by positivity, fun D l a j s y hy s0 h => by
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have n1 : (D.n : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ l
  push_cast at h
  rw [quadratic_form_eq_neg_dot_product] at h
  generalize (n : ℝ) + 1 = ν at h n1
  have h_loc_2383 : 0 < ν := by linarith
  have R : 2 * s ≤ 8 * ν * s := by nlinarith
  have T := exists_real_pair_transform hy (a := a) (c := Pi.single j 1) (convex_halfSpace_im_gt (-(8 * ν * s))).isPreconnected
    (show -(8 * ν * s) < 0 by linarith) fun ζ (m : -(8 * ν * s) < ζ.im) => (le_total 0 ζ.im).elim
      (fun k => (exists_real_pair_transform_1 hy (single_one_nonneg j) _ (by simpa using k)).elim fun _ t => residue_map_ne_zero hy t) fun k => by
        rw [← norm_ne_zero_iff, norm_det_transform_bound hy, G, linear_combination_smul, linear_combination_single, show (I * (2 * ζ.im : ℝ)) • block_mem_lie_algebra_iff (projective_line_zero_count (a.N j)) =
          (2 * I) • block_mem_lie_algebra_iff (ζ.im • projective_line_zero_count (a.N j)) from funext fun i => by simp only [block_mem_lie_algebra_iff, Pi.smul_apply, smul_eq_mul]; push_cast; ring]
        refine mul_ne_zero (inner_product_bound_pos_2 hy).ne' (norm_ne_zero_iff.2 (det_transformed_matrix_ne_zero hy n1 ?_))
        have := mul_le_mul_of_nonneg_right (show ζ.im ^ 2 ≤ (8 * ν * s) ^ 2 by nlinarith)
          (mul_nonneg (sq_nonneg ν) ((matrix_reduction_of_auxiliary_bounds hy).dot_mul_vec_nonneg_of_mem (projective_line_zero_count (a.N j))))
        rw [N.A.approximate_quadratic_form_smul_diag]
        linarith
  have T' : ∀ z : ℂ, -2 * s < z.im → _ := fun z m => chosen_value_spec (T z (show -(8 * ν * s) < z.im by linarith))
  refine ⟨fun z => transform_point y (G a (Pi.single j 1) z), fun t => ‖compatible_residue_maps a (Pi.single j 1) y (I * (2 * t : ℝ))‖ / sum_100 D y,
    (rare_error_matrix_condition hy j).atTop_div_const (inner_product_bound_pos_2 hy), ?_, fun f hf z m => (analytic_at_transformed_germ hy (T' z m) hf).differentiableAt.differentiableWithinAt,
    fun z m => ⟨(single_coordinate_evaluation a j z).subst (motive := fun g => real_pair_transform_condition D g y _) (T' z m), by
      rw [← single_coordinate_evaluation, curve_point_vanishing_of_fiber_hypotheses hy (T' z m), div_mul_cancel₀ _ (inner_product_bound_pos_2 hy).ne']⟩⟩
  obtain ⟨δ, δ0, e⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ν = 1 / 4 := ⟨1 / (4 * ν), by positivity, by field_simp⟩
  have h_le_8259 : δ ≤ 1 := by nlinarith
  have k := residue_norm_comparison hy T (u := 0) (v := I * (2 * -s : ℝ)) (t := 1 + -δ) (by linarith) (by linarith) fun r m => by
    have m : r.im ≤ -(8 * ν * s) := not_lt.1 m
    have shifted_commutator_sandwich_eq_zero := norm_sub_norm_le r (I * (2 * -s : ℝ))
    have mul_106 := mul_le_mul_of_nonneg_left (((le_neg.1 m).trans (neg_le_abs _)).trans (abs_im_le_norm r)) δ0.le
    rw [norm_mul, norm_I, norm_real, Real.norm_of_nonpos (by linarith), norm_sub_rev] at shifted_commutator_sandwich_eq_zero
    rw [zero_sub, norm_neg]
    linarith [congrArg (· * s) e]
  rw [norm_residue_map_zero] at k
  refine (le_div_iff₀ (inner_product_bound_pos_2 hy)).2 (le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ (one_add_mul_le_pow (by linarith) _))
    (inner_product_bound_pos_2 hy).le) k)
  push_cast
  nlinarith⟩
end finite_scale_index.polynomial_differentiation_condition_1.H
