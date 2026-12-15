import P.InvariantSiegelFamily_M39453
import P.TendstoOfFlatValuationTransfer_M74124

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.Ab.H
export finite_scale_index.smooth_action_condition_1 (BoundedAlgebraicInteger bounded_complex_family galois_label_integrality_condition BoundedArithmeticTheta WeightedIrreducibilityBounds siegel_family_number_field_valuation_condition polynomial_group_condition polynomial_system_condition_28 square_corner_polynomial_hypothesis analytic_polynomial_condition_4 differential_growth_estimate EmbeddingParameters GaloisRigidEquations analytic_growth_hypothesis_1 kronecker_local_valuation_condition iterate_growth_polynomial_condition galois_rigid_equations_of_embedding_parameters Inv_100 number_field_absolute_value_comparison integral_differential_condition_2 differential_integrality_condition_2 even_theta_independence)
open Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.analytic_on_complex_ball.P finite_scale_index.is_adjoint_weight_basis.Int_101
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses BoundedCentralizerWitness bounded_complex_family BoundedAlgebraicInteger)
open analytic_on_complex_ball (local_parameter)
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation ThresholdIndexedPath)
open NormedSpace (exp)
section
variable {κ κ' : Type} {β β' : ℝ} {x : κ → ℂ} {x' : κ' → ℂ}
theorem bounded_family_of_powers (h : bounded_complex_family β x) (k : ℕ) (l : k * β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j ^ k) : bounded_complex_family β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨n, s ^ k, pow_ne_zero _ s0, fun i => (e i).elim fun j q => by rw [q, ← mul_pow]; exact smooth_action_condition_1.P.mono (smooth_action_condition_1.P.pow (a j) k) l⟩
theorem bounded_complex_family_of_proportional (h : bounded_complex_family β x) (l : β ≤ β') {x' : κ → ℂ} {c c' : ℂ} (c0 : c ≠ 0) (c1 : c' ≠ 0) (e : ∀ i, c * x i = c' * x' i) : bounded_complex_family β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨fun z => h.1 (funext fun i => (mul_eq_zero.1 ((e i).trans (by simp [z]))).resolve_left c0), s / c * c',
    mul_ne_zero (div_ne_zero s0 c0) c1, fun i => by rw [mul_assoc, ← e, ← mul_assoc, div_mul_cancel₀ _ c0]; exact smooth_action_condition_1.P.mono (a i) l⟩
end
variable {D H : IsHypersurfacePresentation} {l l' : transform_compatible D.n ℚ} {y z : complex_coordinate_condition D.n ℝ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : matrix_transformation_group D.n}
  {t : transform_compatible D.n ℚ} {B B' : ℕ}

end finite_scale_index.is_adjoint_weight_basis.Ab.H
