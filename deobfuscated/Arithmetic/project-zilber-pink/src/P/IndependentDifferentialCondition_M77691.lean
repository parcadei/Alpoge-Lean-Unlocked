import P.AdjoinGeneratorComparison_M88285
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open Matrix finite_scale_index.L
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds ThetaLevelHypotheses SubspaceDivisorData GermExpressionBound valuative_differential_condition)
open N.A (ApproximateQuadraticForm LocalProjectiveCoordinates BoundedLieFiltration Dual OrbitChartFamily PolynomialExpressionBound transfer_invariant_valuation_predicate mem_orbit_chart_family_iff orbit_chart_family_le orbit_chart_family_antitone mem_orbit_chart_family_self approximate_quadratic_form_smul_diag)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix summand_witt_lift matrix_family_regular_at quotient_mk_eq_of_eventually_eq exists_image_pair_of_cartier)
open scoped N.monodromy_comparison_condition
variable {D : IsHypersurfacePresentation} {T C : ℕ} {x y h : complex_coordinate_condition D.n ℝ} {t : transform_compatible D.n ℚ}
theorem independent_differential_condition : independent_derivatives_hypothesis := fun _ => ⟨3, by norm_num, fun _ _ _ _ _ _ _ _ c s a => fixed_of_rational_matrix_bound c s a.1⟩
theorem differential_independence_of_finite_bound (u : differential_independence_condition_3) : differential_independence_1 := fun n => by
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u 3 n
  refine ⟨1 + c + n + 1 + 1, fun D X l s d B t y a ⟨q, q0, bracket_quadratic_form_le, exi_145⟩ m => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + B) l s (d.trans (by exact_mod_cast Nat.le_add_right X B)) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := (finite_family_of_ordered_iso_1 a).1
  have e := fixed_of_rational_matrix_bound le_rfl S r ⟨q, q0, by omega, exi_145⟩ m.2
  obtain ⟨P, b, ψ, -, K, specialize_coefficients⟩ := exists_bounded_witt_lift S
  refine ⟨x, ⟨K.1, ?_⟩, K.wronskian_bounds_of_group_data (by exact_mod_cast t2.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun Z k => ?_⟩
  · have := fixed_summand_witt_lift (h := -h) r (by rw [mulVec_neg, e]) m.2
    rwa [specialize_coefficients, adjoin_generator_comparison] at this
  have p : (0 : ℝ) ≤ X + B := by positivity
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have Y : (2 : ℝ) ≤ X + B + Z + 2 := by linarith
  have matrix_submodule_bound_combined : (T : ℝ) ≤ (X + B + Z + 2) ^ c := by exact_mod_cast t2.trans (Nat.pow_le_pow_left (by omega) c)
  have shifted_commutator_sandwich_eq_zero := (quadratic_form_le_of_wronskian_bound S k y).trans (zero_free_polydisc_mul Y (zero_free_polydisc_mul Y (i := 1) (by rw [pow_one]; linarith) matrix_submodule_bound_combined T.cast_nonneg)
    ((quadratic_value_le_dimension (mem_homogeneous_system_1 m.1)).trans (nat_cast_le_pow_of_le l Y)) ((matrix_reduction_of_auxiliary_bounds m.1).dot_mul_vec_nonneg_of_mem _))
  have mul_106 := zero_free_polydisc_add Y shifted_commutator_sandwich_eq_zero (((quadratic_value_le_dimension (mem_homogeneous_system_1 K.1)).trans (nat_cast_le_pow_of_le l Y)).trans (pow_le_restrict_scalars Y (by omega)))
  rw [deriv_div_sub_of_eigenvectors, quadratic_form_eq_neg_dot_product]
  linarith [zero_free_polydisc_add Y mul_106 mul_106, (matrix_reduction_of_auxiliary_bounds K.1).quadratic_sub_le y x]
theorem polynomial_derivative_independence : derivative_span_condition := fun _ u _ => differential_independence_of_finite_bound u
end finite_scale_index.polynomial_differentiation_condition_1.U
