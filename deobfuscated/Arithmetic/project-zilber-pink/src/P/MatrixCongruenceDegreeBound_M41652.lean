import P.ExistsAdjoinCoeffsOfValuationCover_M40905
import P.ExistsPositiveTraceRatio_M89270
import P.QuadraticFormsBound_M60102
import P.PadicComplexValuationPartialDeriv_M34438
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.Int_101
open Matrix finite_scale_index.L finite_scale_index.analytic_matrix_data.MatrixNorms finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound)
section
variable {a b c N M : ℕ} {α α' : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ}
end
variable {D₀ D : IsHypersurfacePresentation} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ}
theorem matrix_congruence_degree_bound (s₀ : valuative_differential_condition D₀) {s : transform_compatible D₀.n ℚ} (h : ∀ ω ∈ matrix_sequence_congruence D₀, ω * s = s * ω) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds D₀).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds s)) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 3) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ D ι N X, bounded_presentation_embedding D₀ D ι N X →
    ∃ t, t * ι = ι * s ∧ (∀ ω ∈ matrix_sequence_congruence D, ω * t = t * ω) ∧ rational_matrix_bound_2 ((N + 2) ^ c) t := .up (.to_lang_silverman_variety (ext s₀ h) fun R b z => PolynomialMethods.W.Pol_101.exists_bounded_commuting_matrix_1 b s₀ (PolynomialMethods.FiniteVariableFamily.height_growth_bounds_iff.1 z.1).2.1 h (PolynomialMethods.FiniteVariableFamily.ValuedSubfields_1.den b z.2))
theorem matrix_submodule_principle : inverse_and_action_bound_transfer := fun _ => ⟨6, fun D X _ _ k B α y T a h => by
  have i := inverse_height_bound a k h
  have l : T * (X * B) ^ 2 * B ≤ (X + B + T + 2) ^ 6 := by
    rw [show ∀ S : ℕ, S ^ 6 = S * (S * S) ^ 2 * S from fun S => by ring]
    gcongr <;> omega
  have constantZero_1 : 0 < B := h.elim fun _ k => k.1.trans_le k.2.1
  refine ⟨⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (exists_graded_family_model a).e), (exists_graded_family_model a).h⟩, a.2.2.2⟩, ordered_family_iso_inv a, matrix_condition_mono i ?_,
    fun t => wronskian_valuation_bounds_mono (wronskian_valuation_bounds_transform a i t) ((Nat.le_mul_of_pos_right _ constantZero_1).trans l), fun t => germ_bound_of_dvd (germ_expression_bound_transform a h i t) l,
    fun e j => ⟨fun t => by simpa using wronskian_valuation_bounds_transform a j t, fun t => by simpa [e] using germ_expression_bound_transform a h j t⟩⟩
  exact (Nat.mul_le_mul (by omega) (by omega)).trans ((pow_two (X + B + 2)).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩
end finite_scale_index.is_adjoint_weight_basis.Int_101
