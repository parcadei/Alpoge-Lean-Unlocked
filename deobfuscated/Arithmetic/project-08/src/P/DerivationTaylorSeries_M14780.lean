module
public import P.MatrixOrbitCondition_M22951

@[expose] public section

namespace Corollaries_1

open PowerSeries Complex Filter Topology

noncomputable def complex_analytic_factor (z : ℂ) : ℂ :=
  1728 * ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 /
    (ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 - ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2)

noncomputable def mobius_transform (a b c d : ℤ) (τ : ℂ) : ℂ := (a * τ + b) / (c * τ + d)

noncomputable def derivation_taylor_series_1 (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / n.factorial

noncomputable def analytic_parameter_value (j₀ : ℂ) (ψ : ℂ → ℂ) (s : ℂ) : ℂ :=
  (2 * deriv ψ s * deriv (deriv (deriv ψ)) s - 3 * deriv (deriv ψ) s ^ 2) *
      ((j₀ + s) ^ 2 * (j₀ + s - 1728) ^ 2 * ((j₀ + ψ s) ^ 2 * (j₀ + ψ s - 1728) ^ 2)) +
    deriv ψ s ^ 4 * ((j₀ + ψ s) ^ 2 - 1968 * (j₀ + ψ s) + 2654208) *
      ((j₀ + s) ^ 2 * (j₀ + s - 1728) ^ 2) -
    deriv ψ s ^ 2 * ((j₀ + s) ^ 2 - 1968 * (j₀ + s) + 2654208) *
      ((j₀ + ψ s) ^ 2 * (j₀ + ψ s - 1728) ^ 2)

def analytic_polynomial_condition_123 : Prop :=
  ∀ (j₀ : ℤ), j₀ = 0 ∨ j₀ = 1728 → ∀ (u : ℂ) (φ ψ : ℂ⟦X⟧), u ≠ 0 → matrix_orbit_condition (j₀ : ℂ) u φ →
    matrix_orbit_condition (j₀ : ℂ) u ψ → φ = ψ

def analytic_polynomial_condition_9 : Prop :=
  ∀ (j₀ u : ℂ) (ψ : ℂ → ℂ), AnalyticAt ℂ ψ 0 → ψ 0 = 0 → deriv ψ 0 = u →
    (∀ᶠ s in 𝓝 0, analytic_parameter_value j₀ ψ s = 0) → matrix_orbit_condition j₀ u (derivation_taylor_series_1 ψ)

def analytic_polynomial_estimate_8 : Prop :=
  ∀ (j₀ : ℂ) (ψ : ℂ → ℂ) (A : MvPolynomial (Fin 2) ℂ), AnalyticAt ℂ ψ 0 →
    MvPolynomial.aeval ![C j₀ + X, C j₀ + derivation_taylor_series_1 ψ] A = 0 →
      ∀ᶠ s in 𝓝 0, MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A = 0

def analytic_polynomial_bound_19 : Prop :=
  ∀ (p : ℕ) (a b c d : ℤ) (A : MvPolynomial (Fin 2) ℂ) (τ₀ : ℂ), p.Prime → a * d - b * c = p →
    A.degreeOf 1 ≤ p → 0 < τ₀.im → (∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![complex_analytic_factor τ, complex_analytic_factor (mobius_transform a b c d τ)] A = 0) → A = 0

def analytic_polynomial_relation_3 : Prop :=
  ∀ (g R M : ℂ → ℂ) (τ₀ ζ : ℂ) (e : ℕ), 0 < e → IsPrimitiveRoot ζ e → AnalyticAt ℂ g τ₀ →
    g τ₀ = 0 → deriv g τ₀ ≠ 0 → AnalyticAt ℂ R τ₀ → R τ₀ = τ₀ → AnalyticAt ℂ M τ₀ → M τ₀ = τ₀ →
    (∀ᶠ τ in 𝓝 τ₀, g (R τ) = ζ * g τ) → (∀ᶠ τ in 𝓝 τ₀, R (M τ) = M (R τ)) →
      ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧ deriv ψ 0 = deriv M τ₀ ^ e ∧
        ∀ᶠ τ in 𝓝 τ₀, g (M τ) ^ e = ψ (g τ ^ e)

def analytic_polynomial_criterion_2 : Prop :=
  ∀ (p : ℕ) (j₀ : ℤ) (u : ℂ), p.Prime → prime_j_condition p j₀ u →
    ∃ (g R : ℂ → ℂ) (τ₀ ζ : ℂ) (e : ℕ) (a b c d : ℤ), 0 < e ∧ IsPrimitiveRoot ζ e ∧
      0 < τ₀.im ∧ a * d - b * c = p ∧ AnalyticAt ℂ g τ₀ ∧ g τ₀ = 0 ∧ deriv g τ₀ ≠ 0 ∧
      AnalyticAt ℂ R τ₀ ∧ R τ₀ = τ₀ ∧ mobius_transform a b c d τ₀ = τ₀ ∧
      deriv (mobius_transform a b c d) τ₀ ^ e = u ∧ (∀ᶠ τ in 𝓝 τ₀, g (R τ) = ζ * g τ) ∧
      (∀ᶠ τ in 𝓝 τ₀, R (mobius_transform a b c d τ) = mobius_transform a b c d (R τ)) ∧
      ∀ᶠ τ in 𝓝 τ₀, complex_analytic_factor τ = j₀ + g τ ^ e

def analytic_polynomial_bound_9 : Prop :=
  ∀ (j₀ : ℂ) (ψ : ℂ → ℂ) (τ₀ : ℂ) (a b c d : ℤ), 0 < τ₀.im → 0 < a * d - b * c →
    complex_analytic_factor τ₀ = j₀ → AnalyticAt ℂ ψ 0 →
    (∀ᶠ τ in 𝓝 τ₀, complex_analytic_factor (mobius_transform a b c d τ) = j₀ + ψ (complex_analytic_factor τ - j₀)) →
    (∀ᶠ τ in 𝓝[≠] τ₀, complex_analytic_factor τ ≠ j₀) → ∀ᶠ s in 𝓝 0, analytic_parameter_value j₀ ψ s = 0

def analytic_multivariate_condition : Prop :=
  analytic_polynomial_condition_123 → analytic_polynomial_condition_9 → analytic_polynomial_estimate_8 → analytic_polynomial_bound_19 → analytic_polynomial_relation_3 →
    analytic_polynomial_criterion_2 → analytic_polynomial_bound_9 → weierstrass_arithmetic_hypothesis_2

end Corollaries_1
