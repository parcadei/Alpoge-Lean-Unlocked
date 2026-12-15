module
public import P.CosetPolynomialFamily_M87410

@[expose] public section

noncomputable section

namespace w_arith.AmpleCotangent_1

open NumberField Height Module MvPolynomial

def uniform_dimension_bound_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ)
    (g : MvPolynomial (Fin (r + 1)) F), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ s : CosetPolynomialFamily ρ, s.coset_polynomial_condition g →
    ∀ n : ℕ, 0 < n → ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F),
      (∀ j, Tangent_1 ρ z (y j)) → eval z g ≠ 0 → augmented_minor z y ≠ 0 →
        (n + 1 + c) * logHeight z ≤ logHeight (augmented_minor z y) + C

def finite_coset_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (S : Set (Projectivization F (Fin (r + 1) → F))), S.Infinite →
    ∃ n : ℕ, 0 < n ∧ ∀ ε > (0 : ℝ), ∃ (C : ℝ) (S' : Set (Projectivization F (Fin (r + 1) → F))), S' ⊆ S ∧
      S'.Infinite ∧ ∀ P ∈ S', ∃ y : Fin n → Fin (r + 1) → F, augmented_minor P.rep y ≠ 0 ∧
        logHeight (augmented_minor P.rep y) ≤ (n + 1 + ε) * logHeight P.rep + C ∧
        ∀ (G : MvPolynomial (Fin (r + 1)) F) (e : ℕ), G.IsHomogeneous e → (∀ Q ∈ S, eval Q.rep G = 0) →
          ∀ j, ∑ l, y j l * eval P.rep (pderiv l G) = 0

def number_field_polynomial_condition_212 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (b : Fin k) (T : Set (Fin k → F)), T.Infinite →
    (∀ z ∈ T, z b = 1 ∧ ∀ i, z i ≠ 0) →
    ∃ n : ℕ, 0 < n ∧ ∀ ε > (0 : ℝ), ∃ (C : ℝ) (T' : Set (Fin k → F)), T' ⊆ T ∧ T'.Infinite ∧
      ∀ z ∈ T', ∃ y : Fin n → Fin k → F, augmented_minor z y ≠ 0 ∧
        logHeight (augmented_minor z y) ≤ (n + 1 + ε) * logHeight z + C ∧
        ∀ G : MvPolynomial (Fin k) F, (∀ w ∈ T, eval w G = 0) → ∀ j, ∑ l, y j l * eval z (pderiv l G) = 0

def number_field_polynomial_condition_64 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (B : ℝ),
    {P : Projectivization F (Fin (r + 1) → F) | logHeight P.rep ≤ B}.Finite

def number_field_mvpoly_assumption : Prop := uniform_dimension_bound_2 → finite_coset_condition → number_field_polynomial_condition_64 → effective_faltings_cosets_2

def number_field_mvpoly_estimate : Prop := number_field_polynomial_condition_212 → finite_coset_condition

end w_arith.AmpleCotangent_1
