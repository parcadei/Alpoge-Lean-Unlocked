module
public import P.SiegelTransformActionLaws_M48005
public import P.ContinuousDifferentialCondition_M81803
public import P.AffineChartToSections_M13684

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

def polynomial_factor_condition_6 : Prop :=
  ∀ g M : ℕ, 2 ∣ M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (π : Der_100 g M ≃ Der_100 g M) (ζ : Der_100 g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (Der_100 g M), admissible_rank_indices M T → admissible_rank_indices M (T.map π.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
        ∃ (s : ℂ) (A N : Matrix (Fin g) (Fin g) ℂ), s ≠ 0 ∧ IsUnit A.det ∧
          ∀ (z : Fin g → ℂ) (c : Der_100 g M),
            the_102 M (siegel_transform γ τ) (A *ᵥ z) (π c) =
              s * ζ c * exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * the_102 M τ z c

def polynomial_action_condition : Prop :=
  siegel_transform_action_laws → polynomial_elimination_condition_66 → mv_polynomial_filtration_condition → exists_ne_zero_theta_value →
    polynomial_factor_condition_6

def polynomial_relation_condition_8 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ → ∃ ε : ℝ, 0 < ε ∧
    (∀ t : upper_triangular_indices g → ℂ, ‖t‖ < ε → Siegel_1 (upper_triangular_deformation τ t)) ∧
    ∀ c : Der_100 g M,
      ContDiffOn ℂ 1 (fun t => theta_value_at_level M (upper_triangular_deformation τ t) c) (Metric.ball 0 ε)

def polynomial_interpolation_hypothesis : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → period_matrix_bound_2 c τ →
      ∃ f : Frame g M, derivation_divergence M τ f ≠ 0

def exists_nonzero_divergence_siegel_transform : Prop :=
  ∀ g M : ℕ, 2 ∣ M → ∀ γ ∈ symplecticGroup (Fin g) ℤ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    (∃ f : Frame g M, derivation_divergence M τ f ≠ 0) →
      ∃ f : Frame g M, derivation_divergence M (siegel_transform γ τ) f ≠ 0

def polynomial_relation_degree_condition : Prop :=
  siegel_transform_action_laws → polynomial_factor_condition_6 → polynomial_relation_condition_8 →
    exists_nonzero_divergence_siegel_transform

def polynomial_support_condition_9 : Prop :=
  siegel_transform_action_laws → multivariate_polynomial_condition_70 → polynomial_interpolation_hypothesis →
    exists_nonzero_divergence_siegel_transform → mv_polynomial_relation_condition_1

def multivariate_polynomial_relation_14 : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → period_matrix_bound_2 c τ →
      (∃ c' : Der_100 g M, δ ≤ ‖theta_value_at_level M τ c'‖) ∧
      (∀ c' : Der_100 g M, ‖theta_value_at_level M τ c'‖ ≤ C) ∧
      ∀ T : Finset (Der_100 g M), admissible_rank_indices M T →
        ‖eval (period_coordinate_value M τ) (rank_condition_polynomial_1 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def mem_derivation_locus_of_rank_condition : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ x ∈ closure (derivation_coordinate_locus g M),
      (∃ T : Finset (Der_100 g M), admissible_rank_indices M T ∧ eval x (rank_condition_polynomial_1 T) ≠ 0) →
        x ∈ derivation_coordinate_locus g M

def bivariate_polynomial_condition_3 : Prop :=
  siegel_transform_action_laws → multivariate_polynomial_condition_70 → polynomial_factor_condition_6 → polynomial_relation_condition_8 →
    multivariate_polynomial_relation_14 → mem_derivation_locus_of_rank_condition

def theta_relation_ideal_is_prime : Prop :=
  ∀ g M : ℕ, (theta_relation_ideal g M).IsPrime

def polynomial_elimination_condition_47 : Prop :=
  polynomial_relation_condition_8 → theta_relation_ideal_is_prime

def polynomial_relation_elimination_condition : Prop :=
  ∀ (g M : ℕ) (q : Fin (g * (g + 1) / 2 + 2) → MvPolynomial (Der_100 g M) ℂ),
    ∃ R : MvPolynomial (Fin (g * (g + 1) / 2 + 2)) ℂ, R ≠ 0 ∧ aeval q R ∈ theta_relation_ideal g M

def polynomial_reduction_condition_23 : Prop :=
  theta_relation_ideal_is_prime → polynomial_relation_elimination_condition → mv_polynomial_relation_condition_1 → polynomial_relation_condition_8 →
    mem_derivation_locus_of_rank_condition → smooth_map_condition_2 → nonvanishing_locus_dense_in_zero_locus → differential_continuity_condition_26 →
      continuous_differential_condition_5 → polynomial_chart_condition_1

def exists_nonzero_level_two_theta_value : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ →
    ∀ z : Fin g → ℂ, ∃ c : Der_100 g 2, the_102 2 τ z c ≠ 0

def polynomial_degree_of_system_condition : Prop :=
  exists_nonzero_level_two_theta_value → mv_polynomial_degree_condition_4

end w_arith.AbelianHeights_1
