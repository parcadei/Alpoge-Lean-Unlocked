import P.ExistsCountableCompatibleExtension_M14867
import P.LaurentEmbeddingBound_M74981

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1

variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def character_expansion_condition (m : ℕ) (χ : Fin n → A →ₐ[F] F) (η : F⸨X⸩) : Prop := (∀ k < 0, η.coeff k = 0) ∧ ∃ N : ℕ, ∀ c : A,
  (∀ i, χ i c = 0) →
    c.1 ^ N * η ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1)

def character_family_height_bound [NumberField F] (m : ℕ) (χ : Fin n → A →ₐ[F] F) (h : ℝ) : Prop :=
  ∀ (η : InfinitePlace F → F⸨X⸩) (θ : FinitePlace F → F⸨X⸩),
    (∀ v, character_expansion_condition m χ (η v) ∧ (η v).coeff 0 ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → laurent_embedding_condition_1 m A (η v) σ) →
    (∀ v, character_expansion_condition m χ (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧ series_approximation_condition m A (θ v) v.1) →
    {v : FinitePlace F | v ((θ v).coeff 0) ≠ 1}.Finite →
      ∑ v : InfinitePlace F, v.mult * Real.log (v ((η v).coeff 0)) +
        ∑ᶠ v : FinitePlace F, Real.log (v ((θ v).coeff 0)) ≤ h

def compatible_character_extensions (χ : Fin n → A →ₐ[F] F) (χ' : Fin n → exists_countable_compatible_extension A E →ₐ[E] E) : Prop :=
  ∀ i (a : A) (a' : exists_countable_compatible_extension A E), a'.1 = a.1.map (algebraMap F E) → χ' i a' = algebraMap F E (χ i a)

def pointed_mordell_bound (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E], finrank ℚ F ≤ r → ∀ (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F) (S : Finset (FinitePlace F)),
  laurent_genus_condition g A → Function.Injective χ → (∀ w ∉ S, sharp_mordell_character_bound g χ w.1) →
    ∃ χ' : Fin n → exists_countable_compatible_extension A E →ₐ[E] E, compatible_character_extensions χ χ' ∧ ∀ m : ℕ, 0 < m → character_family_height_bound m χ' (m * finrank F E *
      ((1 + ε) * (finite_place_set_weight (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B))

end w_arith.PolynomialLinearAlgebra_1
