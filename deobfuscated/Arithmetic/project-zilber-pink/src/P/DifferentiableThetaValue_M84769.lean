module
public import P.WeierstrassUniformizationPoint_M60445

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix

def differentiability_condition_38 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      γ ∈ symplecticGroup (Fin g) ℤ → matrix_congruence_condition_2 (M * N) γ → Siegel_1 τ →
        period_matrix_relation_2 M τ (siegel_action γ τ) → matrix_congruence_condition_1 M γ

def matrix_differential_condition : Prop :=
  continuous_extension_condition_4 → exists_compatible_nonzero_theta_value → differentiability_condition_38

def exists_siegel_point_with_sign_stabilizer : Prop :=
  ∀ g : ℕ, ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ ∧
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      siegel_action γ τ = τ → γ = 1 ∨ γ = -1

def siegel_action_one_identity : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), siegel_action 1 τ = τ

def differentiable_theta_value_2 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M), Siegel_1 τ →
    Differentiable ℂ fun z => the_102 M τ z c

def exists_quadratic_exponential_representation : Prop :=
  ∀ (g K : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (κ : (Fin g → ℂ) → ℂ), 0 < K → Siegel_1 τ →
    Differentiable ℂ κ → (∀ z, κ z ≠ 0) →
    (∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + (K : ℂ) • weierstrass_uniformization_point τ p q) = Complex.exp (a ⬝ᵥ z + c) * κ z) →
    ∃ (Q : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ z = Complex.exp (z ⬝ᵥ Q *ᵥ z + a ⬝ᵥ z + c)

def differential_matrix_condition_1 : Prop :=
  ∀ (g N : ℕ) (τ τ' R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ), 2 ≤ N → Siegel_1 τ →
    Siegel_1 τ' → (∀ z, theta_data_equivalent N τ τ' z (R *ᵥ z + b)) →
      ∃ (A : Matrix (Fin g) (Fin g) ℂ) (l : Fin g → ℂ) (c : ℂ), ∀ z,
        theta_coordinates N τ' (R *ᵥ z + b) = Complex.exp (z ⬝ᵥ A *ᵥ z + l ⬝ᵥ z + c) • theta_coordinates N τ z

def matrix_derivative_condition_2 : Prop :=
  differentiable_theta_value_2 → theta_coordinates_ne_zero → theta_equiv_implies_scaled_period_shift → differential_continuity_condition_9 →
    exists_quadratic_exponential_representation → differential_matrix_condition_1

def differential_rank_condition : Prop :=
  differential_continuity_condition_9 → theta_coordinates_ne_zero → differential_matrix_condition_1 → differential_approximation

end w_arith.AbelianHeights_1
