module
public import P.AffineFunctionFieldModel_M24128
public import P.TwistedThetaEvaluation_M92227

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField Module IsDedekindDomain MvPolynomial

variable {g M : ℕ}

section AffineRatioCover

variable {L F : Type} [Field L] [Field F] [Algebra L F]

def affine_chart_to_sections (hM : 0 < M) (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F)
    (b : Der_100 g M) : Subalgebra L (evaluation_field hM ρ) :=
  Algebra.adjoin L ({k | IsAlgebraic L k} ∪
    Set.range fun c => evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b)

def evaluation_subring [NumberField L] (hM : 0 < M)
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (b : Der_100 g M) :
    Subring (evaluation_field hM ρ) :=
  Subring.closure ({k | ((algebraMap L (evaluation_field hM ρ)).comp
      (algebraMap (𝓞 L) L)).IsIntegralElem k} ∪
    Set.range fun c => evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b)

def top_differential_form_1 (hM : 0 < M) (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F)
    (b : Der_100 g M) (I : Fin g → Der_100 g M) :
    ⋀[evaluation_field hM ρ]^g Ω[evaluation_field hM ρ⁄L] :=
  exteriorPower.ιMulti _ g fun j =>
    KaehlerDifferential.D L _ (evaluation_coordinate hM ρ (I j) / evaluation_coordinate hM ρ b)

end AffineRatioCover

def differential_form_condition_1 {L K : Type} [Field L] [Field K] [Algebra L K] (S : Subring K) (c : K)
    (ω : ⋀[K]^g Ω[K⁄L]) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K) (u : Fin n → Fin g → Kˣ), (∀ j, a j ∈ S) ∧
    ω = c • ∑ j, a j • exteriorPower.ιMulti K g
      (fun i => ((u j i : K)⁻¹) • KaehlerDifferential.D L K (u j i))

namespace AffineFunctionFieldModel

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : AffineFunctionFieldModel L K g)

def lang_silverman_hypothesis : Prop :=
  ∃ c : L, c ≠ 0 ∧ ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K']
    [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')) (O : ValuationSubring K'),
    (∀ c' : L', w'.valuation L' c' ≤ 1 → algebraMap L' K' c' ∈ O) →
      InLogLattice_1 O (algebraMap L K' c) (m.base_change_volume_form L' K')

def lang_silverman_height_condition_1 : Prop :=
  ∃ (c : L) (n : ℕ) (S : Fin n → Subring K), c ≠ 0 ∧
    (∀ O : ValuationSubring K, (∀ a : 𝓞 L, algebraMap L K a ∈ O) → ∃ k, S k ≤ O.toSubring) ∧
    ∀ k, differential_form_condition_1 (S k) (algebraMap L K c) (m.base_change_volume_form L K)

end AffineFunctionFieldModel

def lang_silverman_conjecture_7 : Prop :=
  ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')), IsAbovePlace_1 w w' →
    ∀ c : L, normalizedLogAbs_1 w w' (algebraMap L L' c) = normalizedLogAbs_1 w w c

def exists_ne_zero_theta_value : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
    ∀ c : Der_100 g M, ∃ z : Fin g → ℂ, the_102 M τ z c ≠ 0

def lang_silverman_conjecture_2 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F), period_evaluation_compatible L i τ M F ρ →
        ∀ c, evaluation_coordinate hM ρ c ≠ 0

def lang_silverman_height_condition : Prop := exists_ne_zero_theta_value → lang_silverman_conjecture_2

def exists_evaluation_coordinate_integral_ratios : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
    ∀ (L : Type) [Field L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F), period_evaluation_compatible L i τ M F ρ →
        ∀ O : ValuationSubring (evaluation_field hM ρ), ∃ b, ∀ c,
          evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b ∈ O

def canonical_height_condition_1 : Prop := lang_silverman_conjecture_2 → exists_evaluation_coordinate_integral_ratios

def volume_form_eq_sum_top_forms : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1 →
          ∀ b, ∃ (n : ℕ) (a : Fin n → evaluation_field hM ρ)
            (I : Fin n → Fin g → Der_100 g M), (∀ j, a j ∈ affine_chart_to_sections hM ρ b) ∧
              m.base_change_volume_form L (evaluation_field hM ρ) = ∑ j, a j • top_differential_form_1 hM ρ b (I j)

def lang_silverman_uniform_bound : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1 →
          ∃ c : L, c ≠ 0 ∧ ∀ b, differential_form_condition_1 (evaluation_subring hM ρ b)
            (algebraMap L (evaluation_field hM ρ) c) (m.base_change_volume_form L (evaluation_field hM ρ))

def lang_silverman_lower_bound : Prop := lang_silverman_conjecture_2 → volume_form_eq_sum_top_forms → lang_silverman_uniform_bound

def lang_silverman_conjecture_6 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1 →
          m.lang_silverman_height_condition_1

def abelian_height_hypothesis : Prop := exists_evaluation_coordinate_integral_ratios → lang_silverman_uniform_bound → lang_silverman_conjecture_6

def lang_silverman_of_height_condition : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AffineFunctionFieldModel L K g),
    m.lang_silverman_height_condition_1 → m.lang_silverman_hypothesis

def arithmetic_height_hypothesis_1 : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AffineFunctionFieldModel L K g),
    m.lang_silverman_hypothesis → ∃ c : L, c ≠ 0 ∧
      ∀ w : HeightOneSpectrum (𝓞 L), m.local_height_contribution w ≤ (normalizedLogAbs_1 w w c : EReal)

def eventually_nonneg_local_height_condition : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      period_relation_ideal_base_change L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1 →
          ∀ᶠ w in Filter.cofinite, 0 ≤ m.local_height_contribution w

def finite_support_local_height_contribution : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : AffineFunctionFieldModel L K g),
    (∃ c : L, c ≠ 0 ∧ ∀ w, m.local_height_contribution w ≤ (normalizedLogAbs_1 w w c : EReal)) →
    (∀ᶠ w in Filter.cofinite, 0 ≤ m.local_height_contribution w) → (Function.support m.local_height_contribution).Finite

def regular_model_local_height_majorant : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1 →
          ∃ c : L, c ≠ 0 ∧ ∀ w, m.local_height_contribution w ≤ (normalizedLogAbs_1 w w c : EReal)

def local_height_bound_and_finite_support : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L),
      embedded_coordinate_condition i (theta_value_at_level M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      period_relation_ideal_base_change L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F),
        period_evaluation_compatible L i τ M F ρ → ∀ m : AffineFunctionFieldModel L (evaluation_field hM ρ) g, m.Regular_1 →
          (∃ c : L, c ≠ 0 ∧ ∀ w, m.local_height_contribution w ≤ (normalizedLogAbs_1 w w c : EReal)) ∧
          (Function.support m.local_height_contribution).Finite

end w_arith.AbelianHeights_1
