module
public import P.PeriodNeighborhood_M54826

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial NumberField

variable {g M : ℕ}

def complex_level_coefficient (M k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ))

def shift_derivation_index (hM : 0 < M) (k : ℕ) (c : Der_100 g M) : Der_100 g M :=
  (c.1, fun j => ⟨k * (c.2 j : ℕ) % M, Nat.mod_lt _ hM⟩)

def rank_condition_coefficient (M k : ℕ) (c : Der_100 g M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ∑ j, ((c.1 j : ℕ) : ℂ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℂ) / M)

def theta_level_condition (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ →
        ∀ (s : L →+* ℂ) (k : ℕ), Nat.Coprime k M →
          (∀ ζ : L, i ζ = complex_level_coefficient M 1 → s ζ = complex_level_coefficient M k) →
          ∀ σ : Der_100 g M ≃ Der_100 g M, (∀ c, σ c = shift_derivation_index hM k c) →
          ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), Siegel_1 τ' ∧
            RingHom.ker ρ = twisted_theta_relation_ideal L s τ' M σ (rank_condition_coefficient M k) ∧
            (fun c => rank_condition_coefficient M k c * theta_value_at_level M τ' (σ c)) = κ • (s ∘ y)

def siegel_coefficient_evaluation_identity (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ →
        ∃ m₀ : AffineFunctionFieldModel L (evaluation_field hM ρ) g,
          ∀ (s : L →+* ℂ) (k : ℕ), Nat.Coprime k M →
            (∀ ζ : L, i ζ = complex_level_coefficient M 1 → s ζ = complex_level_coefficient M k) →
            ∀ σ : Der_100 g M ≃ Der_100 g M, (∀ c, σ c = shift_derivation_index hM k c) →
            ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), Siegel_1 τ' →
              RingHom.ker ρ = twisted_theta_relation_ideal L s τ' M σ (rank_condition_coefficient M k) →
              (fun c => rank_condition_coefficient M k c * theta_value_at_level M τ' (σ c)) = κ • (s ∘ y) →
              ∀ᵐ z, evaluation_field_comparison hM m₀ s τ' σ (rank_condition_coefficient M k) z =
                κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def number_field_degree_bound_condition (g M : ℕ) (hM : 0 < M) (N₁ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L) (κ : ℂ),
      theta_value_at_level M τ = κ • (i ∘ y) → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ m₀ : AffineFunctionFieldModel L (evaluation_field hM ρ) g,
          (∀ᵐ z, evaluation_field_comparison hM m₀ i τ (Equiv.refl _) (fun _ => 1) z =
            κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) →
          affine_model_bound_condition hM ρ y m₀ N₁

def arithmetic_multivariate_hypothesis : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    theta_level_condition g M hM ∧ siegel_coefficient_evaluation_identity g M hM ∧ number_field_degree_bound_condition g M hM N₁

def polynomial_condition_over_number_field_1 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    uniform_level_condition g M hM N₁

def primitive_root_embedding_coprime_power : Prop :=
  ∀ (M : ℕ), 0 < M → ∀ (L : Type) [Field L] (i s : L →+* ℂ),
    (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
    (∃ ζ : L, i ζ = complex_level_coefficient M 1) ∧
      ∃ k : ℕ, Nat.Coprime k M ∧ ∀ ζ : L, i ζ = complex_level_coefficient M 1 → s ζ = complex_level_coefficient M k

def number_field_polynomial_bound_7 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ), Nat.Coprime k M →
    ∃ σ : Der_100 g M ≃ Der_100 g M, ∀ c, σ c = shift_derivation_index hM k c

def level_coefficient_degree_condition : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ),
    (∀ c : Der_100 g M, ‖rank_condition_coefficient M k c‖ = 1) ∧
      (∀ c : Der_100 g M, shift_derivation_index hM 1 c = c) ∧
      (∀ c : Der_100 g M, rank_condition_coefficient M 1 c = 1)

def twisted_theta_ideal_eq_period_ideal_of_trivial : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ),
    twisted_theta_relation_ideal L i τ M (Equiv.refl _) (fun _ => 1) = period_relation_ideal L i τ M

def arithmetic_polynomial_bound_22 : Prop :=
  primitive_root_embedding_coprime_power → number_field_polynomial_bound_7 → level_coefficient_degree_condition → twisted_theta_ideal_eq_period_ideal_of_trivial →
    ∀ (g M : ℕ) (hM : 0 < M) (N₁ : ℕ), theta_level_condition g M hM → siegel_coefficient_evaluation_identity g M hM →
      number_field_degree_bound_condition g M hM N₁ → uniform_level_condition g M hM N₁

def complex_embeddings_conjugate_by_ring_aut : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i s : L →+* ℂ), ∃ φ : ℂ ≃+* ℂ, ∀ a, φ (i a) = s a

def positive_level_condition (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (complex_level_coefficient M 1) = complex_level_coefficient M k →
    ∀ σ : Der_100 g M ≃ Der_100 g M, (∀ c, σ c = shift_derivation_index hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), Siegel_1 τ' ∧
        (fun c => rank_condition_coefficient M k c * theta_value_at_level M τ' (σ c)) = κ • (φ ∘ theta_value_at_level M τ) ∧
        ∀ P : MvPolynomial (Der_100 g M) ℂ,
          (∀ z, eval (fun c => the_102 M τ z c) P = 0) ↔
            ∀ z, eval (fun c => rank_condition_coefficient M k c * the_102 M τ' z (σ c))
              (P.map (φ : ℂ →+* ℂ)) = 0

def arithmetic_polynomial_relation : Prop :=
  primitive_root_embedding_coprime_power → complex_embeddings_conjugate_by_ring_aut →
    ∀ (g M : ℕ) (hM : 0 < M), positive_level_condition g M hM → theta_level_condition g M hM

end w_arith.AbelianHeights_1
