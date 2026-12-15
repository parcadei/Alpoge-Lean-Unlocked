module
public import P.PrescribedLocalFactors_M01398

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

def arithmetic_descent_condition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (l : ℕ), (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) →
    ∀ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℤ, A₁.det = l → A₂.det = l → (∀ s : ℤ, A₁ ≠ s • 1) →
    (∀ s : ℤ, A₂ ≠ s • 1) → ∀ τ₁ τ₂ : ℍ, PrescribedLocalFactors A₁ τ₁ τ₁ → PrescribedLocalFactors A₂ τ₂ τ₂ →
    ∀ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ.det ≠ 0 →
    ψ * A₁.map ((↑) : ℤ → ZMod p) = A₂.map ((↑) : ℤ → ZMod p) * ψ →
    ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, PrescribedLocalFactors X₀ τ₁ τ₂ ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → is_matrix_lift ψ ((k : ℤ) • X₀)

def number_field_bound_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (l : ℕ), (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) →
    ∀ A : Matrix (Fin 2) (Fin 2) ℤ, A.det = l → (∀ s : ℤ, A ≠ s • 1) → ∀ τ : ℍ, PrescribedLocalFactors A τ τ →
    ∀ (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (c : ZMod p), J.trace = 0 → c ≠ 1 →
    A.map ((↑) : ℤ → ZMod p) * J = c • (J * A.map ((↑) : ℤ → ZMod p)) → ∀ a : ZMod p,
    PrescribedLocalFactors (2 • A - A.trace • 1) τ τ ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) →
        is_matrix_lift (a • 1 + J) ((k : ℤ) • (2 • A - A.trace • 1))

end Corollaries_1
