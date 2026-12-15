import P.BlockMemLieAlgebraIff_M45749

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open MvPolynomial

variable (R : Type) [CommRing R] {N q d : ℕ}

def auxiliary_variable_polynomial_1 (G : ℕ) (f : Fin q) : MvPolynomial (auxiliary_variable_index_1 N q d) R := ∏ i : Fin N, X (auxiliary_variable_index_1.u f i) ^ G

def auxiliary_variable_polynomial (G : ℕ) (f : Fin q) : MvPolynomial (auxiliary_variable_index_1 N q d) R := ∏ f' ∈ Finset.univ.erase f, auxiliary_variable_polynomial_1 R G f'

def auxiliary_matrix_equations (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ)
    (j₁ j₂ : Fin N)
    (e G IndependentResidueFamily r : ℕ) : polynomial_block_index_type N q d → MvPolynomial (auxiliary_variable_index_1 N q d) R
  | .inl (ρ, i, b) => X (auxiliary_variable_index_1.n ρ i b) - X (auxiliary_variable_index_1.f670928 ρ) * auxiliary_matrix_polynomial R B (h_loc_13883 ρ) i b
  | .inr (.inl ρ) => X (auxiliary_variable_index_1.n' ρ) - X (auxiliary_variable_index_1.f670928 ρ) * X auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing
  | .inr (.inr (.inl k)) =>
    ![X auxiliary_variable_index_1.exists_bounded_degree_map - (∑ ρ : Fin d, X (auxiliary_variable_index_1.f670928 ρ)) ^ e * X auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing,
      X auxiliary_variable_index_1.exists_scaled_comparison_maps - X auxiliary_variable_index_1.exists_bounded_degree_map * ∏ f : Fin q, auxiliary_variable_polynomial_1 R G f] k
  | .inr (.inr (.inr (.inl (f, i, b)))) => C (M : R) ^ r * auxiliary_matrix_polynomial R B f i b - X (auxiliary_variable_index_1.u f i) ^ r * X
      (auxiliary_variable_index_1.y' f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (auxiliary_variable_index_1.A f) * auxiliary_variable_polynomial R G f) - C (M : R) ^ IndependentResidueFamily,
      C (M₀ : R) * signed_maximal_minor_polynomial R j₁ - X auxiliary_variable_index_1.g * X auxiliary_variable_index_1.a,
      C (M₀ : R) * (signed_maximal_minor_polynomial R j₂ + C (sec_103 : R) * signed_maximal_minor_polynomial R j₁) - X auxiliary_variable_index_1.g * X auxiliary_variable_index_1.block_mem_lie_algebra_iff,
      X auxiliary_variable_index_1.dependent_of_analytic_membership * X auxiliary_variable_index_1.a + X auxiliary_variable_index_1.adjoint_relation_of_comparison * X auxiliary_variable_index_1.block_mem_lie_algebra_iff - C (M₀ : R)] k

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
