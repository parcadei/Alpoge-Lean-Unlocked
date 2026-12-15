module
public import P.BlockMemLieAlgebraIff_M89109

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open MvPolynomial

abbrev fin_prod_bounded_multiindex (N q r₁ : ℕ) : Type := Fin q × (Fin N → Fin (r₁ + 1))

abbrev polynomial_index_family_1 (N q d r₁ : ℕ) : Type :=
  (Fin (N - 1) × Fin N) ⊕ Fin d ⊕ (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ fin_prod_bounded_multiindex N q r₁ ⊕
    (fin_prod_bounded_multiindex N q r₁ × Fin N × Fin (N - 1)) ⊕ fin_prod_bounded_multiindex N q r₁ ⊕ Fin 8

namespace polynomial_index_family_1
variable {N q d r₁ : ℕ}
abbrev y (b : Fin (N - 1)) (i : Fin N) : polynomial_index_family_1 N q d r₁ := .inl (b, i)
abbrev f670928 (ρ : Fin d) : polynomial_index_family_1 N q d r₁ := .inr (.inl ρ)
abbrev n (ρ : Fin d) (i : Fin N) (b : Fin (N - 1)) : polynomial_index_family_1 N q d r₁ := .inr (.inr (.inl (ρ, i, b)))
abbrev n' (ρ : Fin d) : polynomial_index_family_1 N q d r₁ := .inr (.inr (.inr (.inl ρ)))
abbrev u (g : fin_prod_bounded_multiindex N q r₁) : polynomial_index_family_1 N q d r₁ := .inr (.inr (.inr (.inr (.inl g))))
abbrev y' (g : fin_prod_bounded_multiindex N q r₁) (i : Fin N) (b : Fin (N - 1)) : polynomial_index_family_1 N q d r₁ :=
  .inr (.inr (.inr (.inr (.inr (.inl (g, i, b))))))
abbrev A (g : fin_prod_bounded_multiindex N q r₁) : polynomial_index_family_1 N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inl g))))))
abbrev tendsto_of_flat_valuation_transfer (k : Fin 8) : polynomial_index_family_1 N q d r₁ := .inr (.inr (.inr (.inr (.inr (.inr (.inr k))))))
abbrev exists_rational_intertwiner_of_weight_vanishing : polynomial_index_family_1 N q d r₁ := tendsto_of_flat_valuation_transfer 0
abbrev exists_bounded_degree_map : polynomial_index_family_1 N q d r₁ := tendsto_of_flat_valuation_transfer 1
abbrev exists_scaled_comparison_maps : polynomial_index_family_1 N q d r₁ := tendsto_of_flat_valuation_transfer 2
abbrev a : polynomial_index_family_1 N q d r₁ := tendsto_of_flat_valuation_transfer 3
abbrev block_mem_lie_algebra_iff : polynomial_index_family_1 N q d r₁ := tendsto_of_flat_valuation_transfer 4
abbrev g : polynomial_index_family_1 N q d r₁ := tendsto_of_flat_valuation_transfer 5
abbrev dependent_of_analytic_membership : polynomial_index_family_1 N q d r₁ := tendsto_of_flat_valuation_transfer 6
abbrev adjoint_relation_of_comparison : polynomial_index_family_1 N q d r₁ := tendsto_of_flat_valuation_transfer 7
end polynomial_index_family_1

abbrev polynomial_entry_index (N q d r₁ : ℕ) : Type :=
  (Fin d × Fin N × Fin (N - 1)) ⊕ Fin d ⊕ Fin 2 ⊕ (fin_prod_bounded_multiindex N q r₁ × Fin N × Fin (N - 1)) ⊕ Fin 4

section
variable (R : Type) [CommRing R] {N q d r₁ : ℕ}

def indexed_auxiliary_polynomial_2 (B : Fin q → Matrix (Fin N) (Fin N) R) (f : Fin q) (i : Fin N) (b : Fin (N - 1)) :
    MvPolynomial (polynomial_index_family_1 N q d r₁) R :=
  ∑ j : Fin N, C (B f i j) * X (polynomial_index_family_1.y b j)

def indexed_coordinate_poly (j : Fin N) : MvPolynomial (polynomial_index_family_1 N q d r₁) R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) =>
    (X (polynomial_index_family_1.y b (skip_index j i)) : MvPolynomial (polynomial_index_family_1 N q d r₁) R))

def indexed_mv_polynomial (G : fin_prod_bounded_multiindex N q r₁ → ℕ) (g : fin_prod_bounded_multiindex N q r₁) : MvPolynomial (polynomial_index_family_1 N q d r₁) R :=
  ∏ g' ∈ Finset.univ.erase g, X (polynomial_index_family_1.u g') ^ G g'

def matrix_constraint_polynomials (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)
    (e : ℕ) (G : fin_prod_bounded_multiindex N q r₁ → ℕ) (IndependentResidueFamily : ℕ) : polynomial_entry_index N q d r₁ → MvPolynomial (polynomial_index_family_1 N q d r₁) R
  | .inl (ρ, i, b) => X (polynomial_index_family_1.n ρ i b) - X (polynomial_index_family_1.f670928 ρ) * indexed_auxiliary_polynomial_2 R B (h_loc_13883 ρ) i b
  | .inr (.inl ρ) => X (polynomial_index_family_1.n' ρ) - X (polynomial_index_family_1.f670928 ρ) * X polynomial_index_family_1.exists_rational_intertwiner_of_weight_vanishing
  | .inr (.inr (.inl k)) =>
    ![X polynomial_index_family_1.exists_bounded_degree_map - (∑ ρ : Fin d, X (polynomial_index_family_1.f670928 ρ)) ^ e * X polynomial_index_family_1.exists_rational_intertwiner_of_weight_vanishing,
      X polynomial_index_family_1.exists_scaled_comparison_maps - X polynomial_index_family_1.exists_bounded_degree_map * ∏ g : fin_prod_bounded_multiindex N q r₁, X (polynomial_index_family_1.u g) ^ G g] k
  | .inr (.inr (.inr (.inl (g, i, b)))) =>
    C (M : R) ^ r₁ * indexed_auxiliary_polynomial_2 R B g.1 i b - X (polynomial_index_family_1.u g) ^ (g.2 i : ℕ) * X (polynomial_index_family_1.y' g i b)
  | .inr (.inr (.inr (.inr k))) =>
    ![(∑ g : fin_prod_bounded_multiindex N q r₁, X (polynomial_index_family_1.A g) * indexed_mv_polynomial R G g) - C (M : R) ^ IndependentResidueFamily,
      C (M₀ : R) * indexed_coordinate_poly R j₁ - X polynomial_index_family_1.g * X polynomial_index_family_1.a,
      C (M₀ : R) * (indexed_coordinate_poly R j₂ + C (sec_103 : R) * indexed_coordinate_poly R j₁) - X polynomial_index_family_1.g * X polynomial_index_family_1.block_mem_lie_algebra_iff,
      X polynomial_index_family_1.dependent_of_analytic_membership * X polynomial_index_family_1.a + X polynomial_index_family_1.adjoint_relation_of_comparison * X polynomial_index_family_1.block_mem_lie_algebra_iff - C (M₀ : R)] k
end

def polynomial_index_sequence {N q d r₁ : ℕ} : ℕ → polynomial_index_family_1 N q d r₁
  | 0 => polynomial_index_family_1.exists_scaled_comparison_maps
  | _ + 1 => polynomial_index_family_1.block_mem_lie_algebra_iff

end w_arith.Roth_1.Subspace_1
