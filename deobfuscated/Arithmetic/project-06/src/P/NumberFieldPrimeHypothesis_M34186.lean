module
public import P.DistLeOfRareResidueError_M61427

@[expose] public section

open Corollaries_1 AbcStatement_1 Matrix Real Module

namespace PrimeValuations

def number_field_prime_hypothesis_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (P : DifferentialGeneratingSystem) (φ : residue_ring_mod_nat p)
  (j : K), 37 ≤ p → ι j = modular_discriminant P.τ → ComplexityInterpretation ι P.τ φ → admissible_field_set p P.τ → finrank ℚ K ≤ p →
  (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ preserves_edge_data σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) →
  field_height_constant K ≤ 10 ^ 50 * (finrank ℚ K / exists_integral_regular_representation φ + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) *
    (ht j + log p ^ 3 + cont_diff_and_polynomial_of_linear_generators p j) + 10 * log p ^ 2 * (1 + cont_diff_and_polynomial_of_linear_generators p j)

end PrimeValuations
