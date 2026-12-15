module
public import P.AnalyticArithmeticReduction_M46089
public import P.DedekindFieldCondition_M12422
public import P.UniformModelCondition_M38986

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField IsDedekindDomain

def finite_place_local_height_lower_bound : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ N N₁ : ℕ, 0 < N ∧ uniform_level_condition g M hM N₁ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        period_relation_ideal_base_change L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → integral_specialization_condition_1 hM ρ y N₁ →
        ∀ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1 →
          ∃ a : L, a ≠ 0 ∧ ∀ w : HeightOneSpectrum (𝓞 L),
            ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
              Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.local_height_contribution w

def dedekind_prime_condition_31 : Prop :=
  finite_place_local_height_lower_bound → period_compatible_compositum_condition → dedekind_field_extension_condition → local_height_base_change_ramification_inertia →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → uniform_model_condition g M hM) →
    dedekind_field_hypothesis_6

def ideal_norm_condition_12 : Prop :=
  finite_place_local_height_lower_bound → period_compatible_compositum_condition → dedekind_field_extension_condition → local_height_base_change_ramification_inertia →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → uniform_model_condition g M hM) →
    eventually_nonneg_local_height_condition

end w_arith.AbelianHeights_1
