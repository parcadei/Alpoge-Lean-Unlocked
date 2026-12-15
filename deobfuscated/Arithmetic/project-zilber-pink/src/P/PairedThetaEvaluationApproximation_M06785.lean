module
public import P.PairedCoordinateMap_M60257

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

def paired_theta_evaluation_approximation : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel_1 τ →
      (∃ c, the_102 M τ z₀ c ≠ 0) →
      ∀ ε : ℝ, 0 < ε → ∃ O ∈ nhds (theta_coordinate_pair_1 M τ z₀),
        ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), Siegel_1 τ' →
          paired_theta_evaluation M τ' z s r ∈ O →
          ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), Siegel_1 τ'' ∧
            paired_theta_evaluation M τ'' z' s' r' = paired_theta_evaluation M τ' z s r ∧
            (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
            ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def finite_matrix_condition_31 : Prop :=
  period_frame_polynomial_span_condition → mv_polynomial_degree_condition_4 → paired_theta_evaluation_approximation → polynomial_complexity_condition_11

end w_arith.AbelianHeights_1
