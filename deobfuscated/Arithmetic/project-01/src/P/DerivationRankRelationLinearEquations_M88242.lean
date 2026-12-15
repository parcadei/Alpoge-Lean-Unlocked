module

public import P.LevelCoordinateSpace_M89264

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

def derivation_rank_relation_linear_equations (g M : ℕ) : Prop :=
  0 < M → ∀ (I : Option (Fin g) → Der_100 g M) (b : Der_100 g M),
    ∃ (ι : Type) (ℓ : ι → (MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ ×
        MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) →ₗ[ℂ] ℂ),
      (∀ i m, ℓ i (monomial m 1, 0) ∈ coefficient_field M ∧
        ℓ i (0, monomial m 1) ∈ coefficient_field M) ∧
      ∀ A B, derivation_rank_relation M I b A B ↔ ∀ i, ℓ i (A, B) = 0

def polynomial_locus_condition_1 : Prop :=
  ∀ g M : ℕ, level_theta_polynomial_expansion g M → polynomial_size_condition g M → genus_polynomial_condition g →
    derivation_rank_relation_linear_equations g M

end w_arith.AbelianHeights_1
