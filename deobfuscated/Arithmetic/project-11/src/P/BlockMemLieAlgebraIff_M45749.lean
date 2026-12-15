import P.IntegralMatrixFamilyHeight_M51821
import P.AffineRelationSystem_M56484
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open MvPolynomial

abbrev auxiliary_variable_index_1 (N q d : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ (Fin q × Fin N) ⊕
    (Fin q × Fin N × Fin (N - 1)) ⊕ Fin q ⊕ Fin 8

namespace auxiliary_variable_index_1
variable {N q d : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : auxiliary_variable_index_1 N q d := .inl (b, i)
abbrev f670928 (ρ : Fin d) : auxiliary_variable_index_1 N q d := .inr (.inl ρ)
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : auxiliary_variable_index_1 N q d := .inr (.inr (.inl (ρ, i, b)))
abbrev n' (ρ : Fin d) : auxiliary_variable_index_1 N q d := .inr (.inr (.inr (.inl ρ)))
abbrev u (f : Fin q) (i : Fin N) : auxiliary_variable_index_1 N q d := .inr (.inr (.inr (.inr (.inl (f, i)))))
abbrev y' (f : Fin q) (i : Fin N) (b : Fin (N - 1)) : auxiliary_variable_index_1 N q d := .inr (.inr (.inr (.inr (.inr
    (.inl (f, i, b))))))
abbrev A (f : Fin q) : auxiliary_variable_index_1 N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inl f))))))
abbrev tendsto_of_flat_valuation_transfer (k : Fin 8) : auxiliary_variable_index_1 N q d := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev exists_rational_intertwiner_of_weight_vanishing : auxiliary_variable_index_1 N q d := tendsto_of_flat_valuation_transfer 0
abbrev exists_bounded_degree_map : auxiliary_variable_index_1 N q d := tendsto_of_flat_valuation_transfer 1
abbrev exists_scaled_comparison_maps : auxiliary_variable_index_1 N q d := tendsto_of_flat_valuation_transfer 2
abbrev a : auxiliary_variable_index_1 N q d := tendsto_of_flat_valuation_transfer 3
abbrev block_mem_lie_algebra_iff : auxiliary_variable_index_1 N q d := tendsto_of_flat_valuation_transfer 4
abbrev g : auxiliary_variable_index_1 N q d := tendsto_of_flat_valuation_transfer 5
abbrev dependent_of_analytic_membership : auxiliary_variable_index_1 N q d := tendsto_of_flat_valuation_transfer 6
abbrev adjoint_relation_of_comparison : auxiliary_variable_index_1 N q d := tendsto_of_flat_valuation_transfer 7
end auxiliary_variable_index_1

abbrev polynomial_block_index_type (N q d : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (Fin q × Fin N × Fin (N - 1)) ⊕ Fin 4

def skip_index {N : ℕ} (j : Fin N) (i : Fin (N - 1)) : Fin N :=
  ⟨if i.1 < j.1 then i.1 else i.1 + 1, by have := i.2; have := j.2; split_ifs <;> omega⟩

section
variable (R : Type) [CommRing R] {N q d : ℕ}

def auxiliary_matrix_polynomial (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (auxiliary_variable_index_1 N q d) R :=
  ∑ j : Fin N, C (B f i j) * X (auxiliary_variable_index_1.y b j)

def signed_maximal_minor_polynomial (j : Fin N) : MvPolynomial (auxiliary_variable_index_1 N q d) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => (X (auxiliary_variable_index_1.y b (skip_index j i)) :
      MvPolynomial (auxiliary_variable_index_1 N q d) R))

def auxiliary_coordinate_polynomial (f : Fin q) : MvPolynomial (auxiliary_variable_index_1 N q d) R :=
  ∏ f' ∈ Finset.univ.erase f, ∏ i : Fin N, X (auxiliary_variable_index_1.u f' i)

def auxiliary_variable_relation (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ :
    Fin N)
    (e G r : ℕ) : polynomial_block_index_type N q d → MvPolynomial (auxiliary_variable_index_1 N q d) R
  | .inl (ρ, i, b) => X (auxiliary_variable_index_1.n ρ i b) - X (auxiliary_variable_index_1.f670928 ρ) * auxiliary_matrix_polynomial R B (h_loc_13883 ρ) i b
  | .inr (.inl ρ) => X (auxiliary_variable_index_1.n' ρ) - X (auxiliary_variable_index_1.f670928 ρ) * X auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing
  | .inr (.inr (.inl k)) =>
    ![X auxiliary_variable_index_1.exists_bounded_degree_map - (∑ ρ : Fin d, X (auxiliary_variable_index_1.f670928 ρ)) ^ e * X auxiliary_variable_index_1.exists_rational_intertwiner_of_weight_vanishing,
      X auxiliary_variable_index_1.exists_scaled_comparison_maps - X auxiliary_variable_index_1.exists_bounded_degree_map * ∏ f : Fin q, ∏ i : Fin N, X (auxiliary_variable_index_1.u f i) ^ G] k
  | .inr (.inr (.inr (.inl (f, i, b)))) => C (M : R) ^ r * auxiliary_matrix_polynomial R B f i b - X (auxiliary_variable_index_1.u f
      i) ^ r * X (auxiliary_variable_index_1.y' f i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ f : Fin q, X (auxiliary_variable_index_1.A f) * auxiliary_coordinate_polynomial R f) - C (M : R),
      C (M₀ : R) * signed_maximal_minor_polynomial R j₁ - X auxiliary_variable_index_1.g * X auxiliary_variable_index_1.a,
      C (M₀ : R) * (signed_maximal_minor_polynomial R j₂ + C (sec_103 : R) * signed_maximal_minor_polynomial R j₁) - X auxiliary_variable_index_1.g * X auxiliary_variable_index_1.block_mem_lie_algebra_iff,
      X auxiliary_variable_index_1.dependent_of_analytic_membership * X auxiliary_variable_index_1.a + X auxiliary_variable_index_1.adjoint_relation_of_comparison * X auxiliary_variable_index_1.block_mem_lie_algebra_iff - C (M₀ : R)] k
end

def auxiliary_index_rec {N q d : ℕ} : ℕ → auxiliary_variable_index_1 N q d
  | 0 => auxiliary_variable_index_1.exists_scaled_comparison_maps
  | _ + 1 => auxiliary_variable_index_1.block_mem_lie_algebra_iff

end ExplicitBounds_1.EffectiveSubspace_1
