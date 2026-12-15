import P.ExistsApproxOfDecompositionInvariant_M39001
import P.ExistsPositiveTraceRatio_M89270
import P.FiniteDifferentialProperty_M99387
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
theorem real_exp_bound_of_differentiability (u : differential_independence_condition_3) (prime_condition_of_exponent_one : differential_basis_criterion) (qx : periodic_half_plane_decay) : polynomial_elimination_condition_64 := fun n => by
  obtain ⟨c₂, -, prime_condition_of_exponent_one⟩ := prime_condition_of_exponent_one n
  obtain ⟨c₃, -, ry⟩ := finite_differential_property_2 n
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u (c₂ + (c₃ + 4)) n
  refine ⟨c, fun D X l s d Γ Y t B k κ f v a tt ⟨q, q0, bracket_quadratic_form_le, exi_145⟩ com_109 hf b y m mul_le_small_rpow => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + Y + B + k + κ) l s (d.trans (by exact_mod_cast (by omega : X ≤ X + Y + B + k + κ))) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := finite_family_of_ordered_iso_1 a
  have polynomial_bound_transform : rational_matrix_bound_2 T t := ⟨q, q0, by omega, exi_145⟩
  have e := fixed_of_rational_matrix_bound (by omega) S r.1 polynomial_bound_transform m.2
  obtain ⟨P, b', ψ, -, K, specialize_coefficients⟩ := exists_bounded_witt_lift S
  have ex : bifiltration_and_deriv_compatibility_of_over t *ᵥ x = x := by
    have := fixed_summand_witt_lift (h := -h) r.1 (by rw [mulVec_neg, e]) m.2
    rwa [specialize_coefficients, adjoin_generator_comparison] at this
  obtain ⟨s', τ, κ', F, -⟩ := L.dehomogenization_coefficient_spec _ D.L x (L.mem_homogeneous_system_1 K.1) h ((L.lie_matrix_norm_bound D x K.1).2.1.ge S.pt.2.2.1)
  have s0 : 0 < s' := Nat.pos_of_ne_zero fun z => mul_le_small_rpow (by
    subst z
    rw [S.pt.2.2.2, F.sum.trans (Fin.sum_univ_zero _), L.ad_zero_2, NormedSpace.exp_zero, one_mulVec]
    exact K.wronskian_bounds_of_group_data (by exact_mod_cast t2))
  obtain ⟨a', j, n1, power_growth_estimate_of_le_pow⟩ := (prime_condition_of_exponent_one D l T _ y x h s' τ κ' (by omega) S F).2.2.2 t s0 r tt polynomial_bound_transform ex e
  have adjoint_translation_formula := K.2.1
  have adjoint_relation_of_local_coordinates : (0 : ℝ) < T ^ 2 := by positivity
  obtain ⟨β, p, p1, p2, -, transpose_mul_form_eq_form_mul⟩ := ry D l a' j (T ^ 2) y m.1 adjoint_relation_of_local_coordinates (by
    rw [pow_add, mul_assoc, mul_le_iff_le_one_right (by positivity), pow_add] at power_growth_estimate_of_le_pow
    rw [← pow_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (nat_cast_le_pow_of_le le_rfl adjoint_translation_formula) (by positivity))
      (quadratic_form_eq_neg_dot_product y _ ▸ (matrix_reduction_of_auxiliary_bounds m.1).dot_mul_vec_nonneg_of_mem _)).trans power_growth_estimate_of_le_pow)
  replace transpose_mul_form_eq_form_mul : ∀ z : ℂ, -2 * T ^ 2 < z.im → real_pair_transform_condition D (G a' (Pi.single j 1) z) y (β z) ∧
      sum_100 D (β z) * ‖D.automorphy_factor_pow_ne_zero_and_continuous (G a' (Pi.single j 1) z) y‖ ^ 2 = p z.im * sum_100 D y := fun z h => by rw [single_coordinate_evaluation]; exact transpose_mul_form_eq_form_mul z h
  clear prime_condition_of_exponent_one ry u
  obtain ⟨γ, g1, lift_compatibility_of_intertwining⟩ := local_parameter_pow a' j
  obtain ⟨w, wei_121, tez_100, twm_100, analytic_tensor_entry⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero v.2.1.ne' g1
  have cm : ∀ z, Commute ((bifiltration_and_deriv_compatibility_of_over t).map ofReal) (G a' (Pi.single j 1) z) := fun z => by
    have k : Commute ((bifiltration_and_deriv_compatibility_of_over t).map ofReal) (D.complex_structure_intertwine (projective_line_zero_count (a'.N j))) := by
      rw [Commute, SemiconjBy, N.AnalyticDerivatives.ad_of_real, ← local_number_field_estimate, ← local_number_field_estimate, r.1.2, show bifiltration_and_deriv_compatibility_of_over t *ᵥ _ = _ from n1]
    rw [kernel_eq_sum, linear_combination_single]
    exact ((Commute.one_right _).add_right (k.smul_right _)).add_right (((k.pow_right 2).smul_right _).smul_right _)
  have fx : ∀ z : ℂ, -2 * T ^ 2 < z.im → β z ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over t) := fun z hz => ⟨(transpose_mul_form_eq_form_mul z hz).1.1, by
    have k := ((common_zero_iff_of_span_eq D).2.1 _ r).2
    have A := (action_iff_mul_action weighted_projectors_mul_inverse m.1 (product_automorphism_of_fixed_vectors _ _ z) (transpose_mul_form_eq_form_mul z hz).1 (product_automorphism_of_real_1 r.1)).1 (k _ (transpose_mul_form_eq_form_mul z hz).1.1)
    have B := k y m.1
    rw [m.2] at B
    rw [cm, ← action_iff_mul_action weighted_projectors_mul_inverse m.1 (product_automorphism_of_real_1 r.1) B (product_automorphism_of_fixed_vectors _ _ z)] at A
    exact (symplectic_transform_formula weighted_projectors_mul_inverse m.1 (product_automorphism_of_fixed_vectors _ _ z) A).symm.trans (symplectic_transform_formula weighted_projectors_mul_inverse m.1 (product_automorphism_of_fixed_vectors _ _ z) (transpose_mul_form_eq_form_mul z hz).1)⟩
  have cartier_operator_of_perfect_field : pairing_condition_of_abs_det_le (γ ^ w) * t = t * pairing_condition_of_abs_det_le (γ ^ w) := Matrix.ext fun i i' => by
    have := congrFun₂ (lift_compatibility_of_intertwining w ▸ cm _ : Commute ((bifiltration_and_deriv_compatibility_of_over t).map ofReal) (local_parameter D (γ ^ w))).eq i i'
    simp only [mul_apply, map_apply, bifiltration_and_deriv_compatibility_of_over, local_parameter, pairing_condition_of_abs_det_le, ofReal_ratCast] at this ⊢
    refine Rat.cast_injective (α := ℂ) ?_
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using this.symm
  have symmetric_shear_conjugation := pow_nonneg (inner_product_bound_pos_2 m.1).le k
  have key : ∀ z : ℂ, -2 * T ^ 2 < z.im → ‖complex_line_coefficient a' (Pi.single j 1) k f y z * √(sum_100 D y ^ k)‖ ^ 2 * p z.im ^ k ≤ 1 := fun z hz => by
    rw [norm_mul, norm_real, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt symmetric_shear_conjugation, mul_assoc, ← mul_pow, mul_comm (sum_100 D y),
      ← (transpose_mul_form_eq_form_mul z hz).2, curve_point_vanishing_of_fiber_hypotheses m.1 (transpose_mul_form_eq_form_mul z hz).1, automorphy_norm_eq_height_sq m.1 (transpose_mul_form_eq_form_mul z hz).1]
    exact pow_le_one₀ form_weight_nonneg (b _ (fx z hz))
  have w' : (0 : ℝ) < 6 * w := by positivity
  have Q := qx (fun z => complex_line_coefficient a' (Pi.single j 1) k f y z * √(sum_100 D y ^ k)) (T ^ 2) (6 * w) (Real.exp k) adjoint_relation_of_local_coordinates w'
    (fun z hz => ((analytic_at_complex_line_coefficient m.1 (transpose_mul_form_eq_form_mul z hz).1 hf.1.1).differentiableAt.mul_const _).differentiableWithinAt)
    (fun z hz => congrArg (· * _) (line_coefficient_periodic m.1 (transpose_mul_form_eq_form_mul z hz).1 (admissible_of_mem_level analytic_tensor_entry) (lift_compatibility_of_intertwining w) (hf.2 _ twm_100 cartier_operator_of_perfect_field _ (fx z hz))))
    (fun z hz => by
      have shifted_commutator_sandwich_eq_zero := key z (by linarith)
      rw [hz] at shifted_commutator_sandwich_eq_zero
      have mul_106 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) p2 k) (sq_nonneg _)).trans shifted_commutator_sandwich_eq_zero
      rw [one_div, inv_pow, mul_inv_le_iff₀ (by positivity), one_mul] at mul_106
      refine (abs_le_of_sq_le_sq' (mul_106.trans ?_) (Real.exp_pos _).le).2
      rw [← Real.exp_one_pow, pow_right_comm]
      exact pow_le_pow_left₀ zero_le_two (by nlinarith [Real.add_one_le_exp 1]) k)
    (by
      have l1 : Tendsto (fun z : ℂ => p z.im ^ k) (comap im atTop) atTop := (tendsto_pow_atTop com_109.ne').comp (p1.comp tendsto_comap)
      refine squeeze_zero_norm' (a := fun z : ℂ => √((p z.im ^ k)⁻¹)) ?_ (by
        simpa only [Real.sqrt_zero, Pi.inv_apply] using l1.inv_tendsto_atTop.sqrt)
      filter_upwards [l1.eventually_gt_atTop 0, (tendsto_comap (f := im)).eventually_gt_atTop (-2 * T ^ 2)] with z map_zeta_ratio_inv_action determinant_product_equations_of_fintype
      exact Real.le_sqrt_of_sq_le (by rw [inv_eq_one_div, le_div_iff₀ map_zeta_ratio_inv_action]; exact key z determinant_product_equations_of_fintype))
  rw [line_coefficient_zero _ _ m.1, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.exp_add] at Q
  refine Q.trans (Real.exp_le_exp.2 ?_)
  have shifted_commutator_sandwich_eq_zero : (k : ℝ) + κ ≤ T := by exact_mod_cast (by omega : k + κ ≤ T)
  have mul_106 : (w : ℝ) ≤ T := by exact_mod_cast (by have := tez_100.trans v.2.2; omega : w ≤ T)
  have : (k : ℝ) + κ ≤ 2 * Real.pi * T ^ 2 / (6 * w) := (le_div_iff₀ w').2 (by
    nlinarith [mul_le_mul shifted_commutator_sandwich_eq_zero mul_106 w.cast_nonneg T.cast_nonneg, mul_le_mul_of_nonneg_right Real.pi_gt_three.le adjoint_relation_of_local_coordinates.le])
  linarith
theorem differential_span_independence : differential_basis_hypotheses := fun _ u _ r q _ => real_exp_bound_of_differentiability u r q
end finite_scale_index.polynomial_differentiation_condition_1.H
