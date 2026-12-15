module

public import P.ContinuousMatrixCondition_M37677

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix

def prime_residue_condition_15 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      matrix_congruence_condition_2 (M * N) γ →
      ∃ (ε : Der_100 g M → ℂ) (A : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
        (h : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ),
        (∀ c c', chart_compatible M N c c' → ε c = ε c') ∧ ContinuousOn A {τ | Siegel_1 τ} ∧
        ContinuousOn h {x | Siegel_1 x.1} ∧
        ∀ τ, Siegel_1 τ → ∀ z, h (τ, z) ≠ 0 ∧
          ∀ c, the_102 M (siegel_action γ τ) (A τ *ᵥ z) c =
            h (τ, z) * ε c * the_102 M τ z c

def matrix_continuity_condition_8 : Prop :=
  differential_continuity_condition_8 → differential_continuity_condition_23 → exists_differentiable_theta_data_lift → theta_lift_period_increment_constant →
    affine_of_constant_period_increments → theta_equiv_implies_scaled_period_shift → differential_approximation →
    prime_residue_condition_15 → exists_compatible_nonzero_theta_value → continuous_matrix_condition_3

end w_arith.AbelianHeights_1
