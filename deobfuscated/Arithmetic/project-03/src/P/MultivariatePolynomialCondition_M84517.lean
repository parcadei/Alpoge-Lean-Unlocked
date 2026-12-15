module
public import P.MatrixCriterionOfPolynomialRelations_M16864
public import P.FiniteMatrixCondition_M62944
public import P.DifferentiableThetaValue_M84769

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix MvPolynomial Complex

def level_two_theta_cone_by_homogeneous_equations : Prop :=
  ∀ g : ℕ, ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
    ∀ y : Der_100 g 2 → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (Der_100 g 2) ℂ, G.IsHomogeneous k →
        (∀ z, eval (theta_coordinates 2 τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • theta_coordinates 2 τ z

def theta_equivalence_of_scaled_period_data_1 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → Siegel_1 τ' →
      (∀ p q, theta_data_equivalent 2 τ τ' (scaled_period_vector τ M p q) (scaled_period_vector τ' M p q)) →
        ∀ z, ∃ z', theta_data_equivalent 2 τ τ' z z'

def theta_equivalence_extension_criterion : Prop :=
  differential_continuity_hypothesis_3 → uniformization_differentiability_condition → level_two_theta_cone_by_homogeneous_equations → theta_equivalence_of_scaled_period_data_1

def multivariate_polynomial_condition_2 : Prop :=
  ∀ (g : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ), Siegel_1 τ → Siegel_1 τ' →
    (∀ z, ∃ z', theta_data_equivalent 2 τ τ' z z') →
      ∃ (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), ∀ z, theta_data_equivalent 2 τ τ' z (R *ᵥ z + b)

def polynomial_descent_condition : Prop :=
  ∀ (g : ℕ) (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), Siegel_1 τ → Siegel_1 τ' →
    (∀ z, theta_data_equivalent 2 τ τ' z (R *ᵥ z + b)) →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
        theta_coordinates 2 τ' (R *ᵥ z + b) =
          Complex.exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) • theta_coordinates 2 τ z

def affine_theta_exponential_factor_criterion : Prop :=
  differentiable_theta_value_2 → uniformization_differentiability_condition → exists_double_period_translation_1 →
    differential_continuity_condition_9 → exists_quadratic_exponential_representation → polynomial_descent_condition

def exists_congruent_symplectic_siegel_action : Prop :=
  ∀ (g M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (R : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → ℂ), 0 < M → 2 ∣ M → Siegel_1 τ → Siegel_1 τ' →
    (∀ z, theta_data_equivalent 2 τ τ' z (R *ᵥ z + b)) →
    (∀ p q, ∃ p' q' : Fin g → ℤ,
      R *ᵥ scaled_period_vector τ M p q + b = scaled_period_vector τ' M p q + ((2 : ℕ) : ℂ) • weierstrass_uniformization_point τ' p' q') →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      matrix_congruence_condition_2 (M * 2) γ ∧ τ' = siegel_action γ τ

def symplectic_congruence_of_affine_theta_descent : Prop :=
  differential_continuity_condition_9 → uniformization_differentiability_condition → polynomial_descent_condition →
    exists_congruent_symplectic_siegel_action

def exists_compatible_nonzero_theta_chart : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M), 0 < M → 2 ∣ M →
    Siegel_1 τ → ∃ c', chart_compatible M 2 c c' ∧ theta_value_at_level M τ c' ≠ 0

def theta_nonvanishing_of_differentiability : Prop :=
  uniformization_differentiability_condition → exists_compatible_nonzero_theta_chart

def multivariate_polynomial_condition_10 : Prop :=
  ∀ g : ℕ, ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → 2 * K ∣ M →
    ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → Siegel_1 τ' → period_matrix_relation_2 M τ τ' →
      ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
        matrix_congruence_condition_2 (M * 2) γ ∧ τ' = siegel_action γ τ

def symplectic_witness_of_theta_inverse : Prop :=
  differential_continuity_condition_8 → theta_equivalence_of_scaled_period_data_1 → multivariate_polynomial_condition_2 →
    exists_double_period_translation_1 → exists_congruent_symplectic_siegel_action → multivariate_polynomial_condition_10

def theta_equivalence_of_symplectic_criteria : Prop :=
  multivariate_polynomial_condition_10 → matrix_group_generation_condition → exists_compatible_nonzero_theta_chart →
    theta_data_equivalence_of_period_relation

def polynomial_transfer_condition_1 : Prop :=
  multivariate_polynomial_condition_10 → matrix_group_generation_condition → exists_compatible_nonzero_theta_chart →
    uniformization_differentiability_condition → finite_matrix_condition_6 → theta_multiplier_sq_mul_det_eq_one →
      scaled_frame_eq_of_paired_theta_eval_eq

def local_theta_representatives_of_period_criteria : Prop :=
  multivariate_polynomial_condition_10 → finite_matrix_condition_6 → prime_residue_condition_15 →
    exists_compatible_nonzero_theta_chart → continuous_matrix_condition_3

def congruence_action_of_differentiability : Prop :=
  finite_matrix_condition_6 → uniformization_differentiability_condition → matrix_group_condition_2

def polynomial_scaling_condition_1 : Prop :=
  period_frame_polynomial_span_condition → mv_polynomial_degree_condition_4 → admissible_rank_indices_map_shift → uniformization_differentiability_condition →
    theta_data_equivalence_of_period_relation → level_coefficient_degree_condition →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      level_relation_vanishing_under_aut g M hM → positive_level_condition_2 g M hM

def polynomial_atlas_condition_10 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → period_frame_monic_theta_relation g M

end w_arith.AbelianHeights_1
