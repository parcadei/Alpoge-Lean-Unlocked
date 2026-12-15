import P.LieWordBoundOfInjectiveSumElim_M13999
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
local instance (priority := 500) PolynomialMethods.FiniteVariableFamily.h_arg_4902 {Sₜ h_arg_4810} {h_arg_1623 : Type} {h_arg_14485 : h_arg_1623 → ℝ} {n : h_arg_1623 → ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => delta% finite_scale_index.polynomial_differentiation_condition_1.U.e2 (n h_arg_2744)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => finite_scale_index.polynomial_differentiation_condition_1.U.e2 (n h_arg_2744)) h_arg_4810 := h_arg_10291
local instance (priority := 500) PolynomialMethods.FiniteVariableFamily.h_arg_10758 {Sₜ h_arg_4810} {h_arg_1623 : Type} {h_arg_14485 : h_arg_1623 → ℝ} {n : h_arg_1623 → ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => delta% finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation (n h_arg_2744)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.ModularBranchData h_arg_14485 fun h_arg_2744 => finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation (n h_arg_2744)) h_arg_4810 := h_arg_10291
local instance PolynomialMethods.FiniteVariableFamily.h_arg_14759 {Sₜ h_arg_4810} {n : ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (delta% finite_scale_index.polynomial_differentiation_condition_1.U.e2 n)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (finite_scale_index.polynomial_differentiation_condition_1.U.e2 n)) h_arg_4810 := h_arg_10291
local instance PolynomialMethods.FiniteVariableFamily.h_arg_1491 {Sₜ h_arg_4810} {n : ℕ} [h_arg_10291 : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (delta% finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation n)) h_arg_4810] : PolynomialMethods.FiniteVariableFamily.has_normalized_inverse_data Sₜ (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds (finite_scale_index.polynomial_differentiation_condition_1.U.eval_product_coeff_relation n)) h_arg_4810 := h_arg_10291
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open Matrix finite_scale_index.L
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds ThetaLevelHypotheses SubspaceDivisorData GermExpressionBound valuative_differential_condition)
open N.A (ApproximateQuadraticForm LocalProjectiveCoordinates BoundedLieFiltration Dual OrbitChartFamily PolynomialExpressionBound transfer_invariant_valuation_predicate mem_orbit_chart_family_iff orbit_chart_family_le orbit_chart_family_antitone mem_orbit_chart_family_self approximate_quadratic_form_smul_diag)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix summand_witt_lift matrix_family_regular_at quotient_mk_eq_of_eventually_eq exists_image_pair_of_cartier)
open scoped N.monodromy_comparison_condition
variable {n : ℕ} {D : IsHypersurfacePresentation}
theorem polynomial_criterion_of_measure_family (w : measure_family_condition) : uniform_presentation_condition (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 9)) (Sₜ := PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily.top) fun c D X => 0 < c ∧ ∀ Z y, WronskianValuationBounds D Z y → ∃ P, matrix_action_bound D y P ((X + Z + 2) ^ c) := fun n =>
  let (.intro (b := _) c w) := w n
  ⟨c + 1, fun D X l s d => ⟨c.succ_pos, fun Z y k =>
    have Y : (2 : ℝ) ≤ X + Z + 2 := le_add_of_nonneg_left (by positivity)
    (w D X l s d 3 Z y k).1.imp fun P a => ⟨k.1, Y.trans (le_self_pow₀ (by linarith) c.succ_ne_zero), fun i => by
      rw [pullback_eq_cast_transpose_row, ← quadratic_form_eq_neg_dot_product]
      exact (a i).trans (pow_le_restrict_scalars Y c.le_succ)⟩⟩⟩
theorem finset_bound_of_measure_family (w : measure_family_condition) : polynomial_system_hypothesis_1 := fun n => by
  classical
  obtain ⟨c, w⟩ := polynomial_criterion_of_measure_family w n
  refine ⟨1 + c * (e2 n + (eval_product_coeff_relation n + 3 * n + 4 + 3) * (3 * (n * n))), fun D X l s d Γ Y B v => ?_⟩
  obtain ⟨c0, w⟩ := w D X l s d
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have exi_122 : (0 : ℝ) ≤ B := B.cast_nonneg
  have t1 : (X + B + 2 : ℝ) ≤ (X + B + 2) ^ c := le_self_pow₀ (by linarith) c0.ne'
  obtain ⟨S, c1, c2⟩ := aeval_vanishes_iff_of_ordered_iso l (T := (X + B + 2) ^ c) (by linarith)
  obtain ⟨R, r1, r2⟩ := factorial_cardinality_bound v
  refine ⟨(R ×ˢ S).image fun p => (pairing_condition_of_abs_det_le p.1 * p.2.1 * pairing_condition_of_abs_det_le p.1⁻¹, arithmeticAction_1 p.1 p.2.2), Finset.card_image_le.trans ?_, fun α x a b e k => ?_⟩
  · rw [← pow_mul] at c1
    rw [Finset.card_product, pow_add, pow_one]
    exact Nat.mul_le_mul (by omega) (le_trans (by exact_mod_cast c1) (Nat.pow_le_pow_left (show X + B + 2 ≤ _ by omega) _))
  obtain ⟨P, u⟩ := w B x k
  obtain ⟨γ, g, p, m, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := c2 B α x P (by linarith) a b e u
  obtain ⟨δ, m', g', g2⟩ := r2 γ g
  have r := finite_family_of_congruent_lift g'
  refine ⟨_, g2, _, Finset.mem_image_of_mem _ (Finset.mk_mem_product m' m), ?_, ?_, r.2 _ spe_100, ?_⟩
  · show exists_congruent_lift_of_small_coordinates ℚ δ * p.1 * exists_congruent_lift_of_small_coordinates ℚ δ⁻¹ * exists_congruent_lift_of_small_coordinates ℚ (δ * γ) = exists_congruent_lift_of_small_coordinates ℚ (δ * γ) * α
    rw [mul_assoc, ← lift_mul_eq_lift_add, inv_mul_cancel_left, lift_mul_eq_lift_add, mul_assoc, mul_assoc]
    exact congrArg _ e1
  · show bifiltration_and_deriv_compatibility_of_over _ *ᵥ exists_congruent_lift_of_small_coordinates ℝ δ *ᵥ p.2 = exists_congruent_lift_of_small_coordinates ℝ δ *ᵥ p.2
    rw [over_mul, over_mul, base_change_matrix_eq, base_change_matrix_eq, mulVec_mulVec, mul_assoc, (lift_mul_inv_and_inv_mul δ).2, mul_one, ← mulVec_mulVec]
    exact congrArg _ e2
  · rw [← quotient_mk_eq_of_eventually_eq, ← quadratic_form_map_mul_vec r.1, mulVec_sub] at finite_prime_condition_of_max_valuation_diff
    rw [← quotient_mk_eq_of_eventually_eq, local_approximation_bound.matrix_mul_action_eq_comp_apply]
    exact finite_prime_condition_of_max_valuation_diff
theorem differential_linear_independence_1 : independent_differentials := fun _ => finset_bound_of_measure_family
end finite_scale_index.polynomial_differentiation_condition_1.U
