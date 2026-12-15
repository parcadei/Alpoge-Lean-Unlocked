module
public import P.PeriodLatticeVector_M49767

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

def differentiable_factorization_with_period_law : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel_1 Ω →
    ∀ G H : (Fin g → ℂ) → ℂ, Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
      G (z + period_lattice_vector_1 M Ω m) * H z = G z * H (z + period_lattice_vector_1 M Ω m)) →
    ∃ (φ : (Fin g ⊕ Fin g → ℤ) → (Fin g → ℂ) → ℂ) (A B : (Fin g → ℂ) → ℂ),
      (∀ m, Differentiable ℂ (φ m)) ∧ Differentiable ℂ A ∧ Differentiable ℂ B ∧
      (∃ z, B z ≠ 0) ∧ (∀ m z, B (z + period_lattice_vector_1 M Ω m) = exp (φ m z) * B z) ∧
      ∀ z, G z * B z = H z * A z

def exponential_twist_translation_condition : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel_1 Ω →
    ∀ (φ : (Fin g ⊕ Fin g → ℤ) → (Fin g → ℂ) → ℂ) (B : (Fin g → ℂ) → ℂ),
    (∀ m, Differentiable ℂ (φ m)) → Differentiable ℂ B → (∃ z, B z ≠ 0) →
    (∀ m z, B (z + period_lattice_vector_1 M Ω m) = exp (φ m z) * B z) →
    ∃ (h : (Fin g → ℂ) → ℂ) (α : (Fin g ⊕ Fin g → ℤ) → ℂ) (β : (Fin g ⊕ Fin g → ℤ) → Fin g → ℂ),
      Differentiable ℂ h ∧
      ∀ m z, exp (h (z + period_lattice_vector_1 M Ω m)) * B (z + period_lattice_vector_1 M Ω m) =
        exp (α m + β m ⬝ᵥ z) * (exp (h z) * B z)

def matrix_differential_condition_13 : Prop :=
  differentiable_factorization_with_period_law → exponential_twist_translation_condition → differential_polynomial_condition_27

end w_arith.AbelianHeights_1
