import P.PairedCoreCondition_M99833
import P.ExistsPositiveTraceRatio_M89270
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
namespace finite_scale_index.is_adjoint_weight_basis
open W (valuative_differential_condition bounded_presentation_embedding)
def bounded_level_intertwining_lift : Prop := ∀ n, PolynomialMethods.FiniteVariableFamily.determinant_product_equations (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 16) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ (D D' : IsHypersurfacePresentation) p (N : ℕ), D.n ≤ n → valuative_differential_condition D → valuative_differential_condition D' → bounded_presentation_embedding D' D p N N → |(scaled_mul_mem_filtration D'.L ℤ).det| ≤ N →
  ∃ q, 0 < q ∧ q ≤ (N + 2) ^ c ∧ ∀ M, ∀ γ' ∈ D'.norm_kronecker_eq_mul (M * q), ∃ γ ∈ D.norm_kronecker_eq_mul (3 * M), polynomial_differentiation_condition_1.pairing_condition_of_abs_det_le γ * p = p * polynomial_differentiation_condition_1.pairing_condition_of_abs_det_le γ'
theorem bounded_level_intertwining_lift.padic_complex_valuation_partial_deriv : bounded_level_intertwining_lift  → paired_core_condition_1  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance bounded_level_intertwining_lift.coe : Coe (bounded_level_intertwining_lift ) (paired_core_condition_1 ) := ⟨bounded_level_intertwining_lift.padic_complex_valuation_partial_deriv⟩
end finite_scale_index.is_adjoint_weight_basis
