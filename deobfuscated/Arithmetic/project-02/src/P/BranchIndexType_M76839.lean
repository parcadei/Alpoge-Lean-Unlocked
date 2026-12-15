import P.CharacterExpansionCondition_M14599

open NumberField Module
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1

def branch_index_type : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 0 < g →
  ∃ (A : Subalgebra F F⸨X⸩) (χ : Fin 2 → A →ₐ[F] F) (I : Ideal A), laurent_genus_condition g A ∧ exists_countable_compatible_extension A F = A ∧
    Function.Injective χ ∧ (I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (A ⧸ I) = 2) ∧ ∀ m : ℕ, 0 < m → ∃ η θ : F⸨X⸩,
      (laurent_approximation m A η ∧ character_expansion_condition m χ η ∧ η.coeff 0 ≠ 0 ∧ ∀ σ, laurent_embedding_condition_1 m A η σ) ∧
      (laurent_approximation m A θ ∧ character_expansion_condition m χ θ ∧ θ.coeff 0 ≠ 0 ∧ ∀ v, series_approximation_condition m A θ v) ∧
      {v : FinitePlace F | v (θ.coeff 0) ≠ 1}.Finite

end w_arith.PolynomialLinearAlgebra_1
