module

public import P.PairedThetaEvaluationApproximation_M06785
public import P.PolynomialRelationOfMatrixConditions_M47655

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

def matrix_continuity_condition_9 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ),
    (∃ c, theta_value_at_level M τ c ≠ 0) → (∃ c, the_102 M τ z₀ c ≠ 0) →
      ∃ O ∈ nhds (theta_coordinate_pair_1 M τ z₀), ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
        (s r : ℂ), paired_theta_evaluation M τ' z s r ∈ O → s ≠ 0 ∧ r ≠ 0

def continuous_matrix_condition_2 : Prop :=
  ∀ g M : ℕ, ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
    paired_theta_evaluation M p.1 p.2.1 p.2.2.1 p.2.2.2) {p | Siegel_1 p.1}

def matrix_continuity_hypothesis : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel_1 τ →
      (∃ c, the_102 M τ z₀ c ≠ 0) →
      ∃ K : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ), IsCompact K ∧
        (∀ p ∈ K, Siegel_1 p.1) ∧ ∃ O ∈ nhds (theta_coordinate_pair_1 M τ z₀),
          ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), Siegel_1 τ' →
            paired_theta_evaluation M τ' z s r ∈ O →
            ∃ p ∈ K, paired_theta_evaluation M p.1 p.2.1 p.2.2.1 p.2.2.2 = paired_theta_evaluation M τ' z s r

def continuous_matrix_condition_3 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel_1 τ →
      (∃ c, the_102 M τ z₀ c ≠ 0) →
      ∀ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ, Siegel_1 p.1 →
        paired_theta_evaluation M p.1 p.2.1 p.2.2.1 p.2.2.2 = theta_coordinate_pair_1 M τ z₀ →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ q in nhds p, Siegel_1 q.1 →
          ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), Siegel_1 τ'' ∧
            paired_theta_evaluation M τ'' z' s' r' = paired_theta_evaluation M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
            (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
            ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def continuous_matrix_condition : Prop :=
  continuous_matrix_condition_2 → matrix_continuity_hypothesis → continuous_matrix_condition_3 →
    paired_theta_evaluation_approximation

def continuous_matrix_family_hypothesis : Prop :=
  multivariate_polynomial_condition_70 → theta_data_equivalence_of_period_relation → theta_equiv_implies_scaled_period_shift → paired_theta_evaluation_approximation

end w_arith.AbelianHeights_1
