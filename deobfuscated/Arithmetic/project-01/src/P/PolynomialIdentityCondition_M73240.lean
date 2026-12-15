module
public import P.ThetaPartialDerivative_M40513

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

def polynomial_identity_condition_2 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (μ : ℝ) (e : Equiv.Perm (Der_100 g M))
      (e' : Equiv.Perm (Der_100 g 2)), period_matrix_bound_1 c τ' ∧ 0 < μ ∧
      (∀ a s, characteristic_compatibility a s → characteristic_compatibility (e a) (e' s)) ∧
      (∀ a, ‖theta_value_at_level M τ a‖ = μ * ‖theta_value_at_level M τ' (e a)‖) ∧
      ∀ f : Frame g M, ‖derivation_divergence M τ f‖ = μ ^ matrix_size_bound_3 g * ‖derivation_divergence M τ' (e ∘ f)‖

def framed_cone_condition (g M : ℕ) : Prop :=
  ∀ (T : ℕ) (P : MvPolynomial (Der_100 g M) ℚ),
    P.IsHomogeneous (matrix_size_bound_3 g * T) →
    (∃ C : ℝ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ‖MvPolynomial.aeval (theta_value_at_level M τ) P‖ ≤ C * ‖derivation_divergence M τ‖ ^ T) →
    ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Frame g M) ℚ), (∀ j, (Q j).IsHomogeneous (j * T)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
        MvPolynomial.aeval (theta_value_at_level M τ) P ^ m + ∑ j ∈ Finset.range m,
          MvPolynomial.aeval (derivation_divergence M τ) (Q (m - j)) * MvPolynomial.aeval (theta_value_at_level M τ) P ^ j = 0

def eventual_framed_cone_at_multiples_of_four : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M → framed_cone_condition g M

end w_arith.AbelianHeights_1
