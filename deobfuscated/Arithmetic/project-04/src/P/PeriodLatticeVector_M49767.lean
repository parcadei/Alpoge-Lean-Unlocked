module
public import P.PeriodPointOpenSetCondition_M48316

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix MvPolynomial Complex

variable {g : ℕ}

def period_lattice_vector_1 (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (m : Fin g ⊕ Fin g → ℤ) : Fin g → ℂ :=
  (M : ℂ) • (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)

def theta_term_on_sum_lattice (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (e : ℕ) (m : Fin g ⊕ Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  exp (e * (-(Real.pi * I * ((fun j => (M : ℂ) * m (Sum.inl j)) ⬝ᵥ
      Ω *ᵥ fun j => (M : ℂ) * m (Sum.inl j))) -
    2 * Real.pi * I * ((fun j => (M : ℂ) * m (Sum.inl j)) ⬝ᵥ z)))

def differential_polynomial_condition_27 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel_1 Ω →
    ∀ G H : (Fin g → ℂ) → ℂ, Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
      G (z + period_lattice_vector_1 M Ω m) * H z = G z * H (z + period_lattice_vector_1 M Ω m)) →
    ∃ (α : (Fin g ⊕ Fin g → ℤ) → ℂ) (β : (Fin g ⊕ Fin g → ℤ) → Fin g → ℂ)
      (A B : (Fin g → ℂ) → ℂ), Differentiable ℂ A ∧ Differentiable ℂ B ∧ (∃ z, B z ≠ 0) ∧
      (∀ m z, A (z + period_lattice_vector_1 M Ω m) = exp (α m + β m ⬝ᵥ z) * A z) ∧
      (∀ m z, B (z + period_lattice_vector_1 M Ω m) = exp (α m + β m ⬝ᵥ z) * B z) ∧
      ∀ z, G z * B z = H z * A z

def polynomial_differential_condition_14 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel_1 Ω →
    ∀ (α : (Fin g ⊕ Fin g → ℤ) → ℂ) (β : (Fin g ⊕ Fin g → ℤ) → Fin g → ℂ)
      (B : (Fin g → ℂ) → ℂ), Differentiable ℂ B → (∃ z, B z ≠ 0) →
    (∀ m z, B (z + period_lattice_vector_1 M Ω m) = exp (α m + β m ⬝ᵥ z) * B z) →
    ∃ (e : ℕ) (S : (Fin g → ℂ) → ℂ), Differentiable ℂ S ∧ (∃ z, S z ≠ 0) ∧
      ∀ m z, S (z + period_lattice_vector_1 M Ω m) * exp (α m + β m ⬝ᵥ z) = theta_term_on_sum_lattice M Ω e m z * S z

def polynomial_derivative_bound_4 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel_1 Ω →
    ∀ (e : ℕ) (F : (Fin g → ℂ) → ℂ), Differentiable ℂ F →
    (∀ m z, F (z + period_lattice_vector_1 M Ω m) = theta_term_on_sum_lattice M Ω e m z * F z) →
    ∃ P : MvPolynomial (Der_100 g M) ℂ, P.IsHomogeneous e ∧
      ∀ z, F z = eval (fun c => the_102 M Ω z c) P

def multivariate_derivative_condition_1 : Prop :=
  differential_polynomial_condition_27 → polynomial_differential_condition_14 → polynomial_derivative_bound_4 → geometric_differential_condition_2

end w_arith.AbelianHeights_1
