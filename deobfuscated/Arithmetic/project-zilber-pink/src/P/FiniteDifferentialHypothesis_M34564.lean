module
public import P.DifferentiableFactorizationWithPeriodL_M66742

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

def finite_differential_hypothesis : Prop :=
  ∀ (g : ℕ) (G H : (Fin g → ℂ) → ℂ), Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    ∃ A B : (Fin g → ℂ) → ℂ, Differentiable ℂ A ∧ Differentiable ℂ B ∧ (∃ z, B z ≠ 0) ∧
      (∀ z, G z * B z = H z * A z) ∧
      ∀ A' B' : (Fin g → ℂ) → ℂ, Differentiable ℂ A' → Differentiable ℂ B' →
        (∀ z, G z * B' z = H z * A' z) →
          ∃ C : (Fin g → ℂ) → ℂ, Differentiable ℂ C ∧ ∀ z, B' z = C z * B z

def finite_coordinate_differentiability : Prop :=
  finite_differential_hypothesis → differentiable_factorization_with_period_law

end w_arith.AbelianHeights_1
