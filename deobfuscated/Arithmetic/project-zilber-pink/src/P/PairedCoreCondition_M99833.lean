import P.CompatibleLevelOperators_M07053

set_option autoImplicit false
namespace finite_scale_index.is_adjoint_weight_basis
open W (valuative_differential_condition bounded_presentation_embedding)
def paired_core_condition_1 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : IsHypersurfacePresentation) p (N : ℕ), D.n ≤ n → valuative_differential_condition D → valuative_differential_condition D' → bounded_presentation_embedding D' D p N N → |(scaled_mul_mem_filtration D'.L ℤ).det| ≤ N →
  ∃ q, 0 < q ∧ q ≤ (N + 2) ^ c ∧ ∀ M, ∀ γ' ∈ D'.norm_kronecker_eq_mul (M * q), ∃ γ ∈ D.norm_kronecker_eq_mul (3 * M), polynomial_differentiation_condition_1.pairing_condition_of_abs_det_le γ * p = p * polynomial_differentiation_condition_1.pairing_condition_of_abs_det_le γ'
end finite_scale_index.is_adjoint_weight_basis
