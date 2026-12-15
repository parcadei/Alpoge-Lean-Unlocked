module
public import P.PeriodLatticeVector_M49767

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix MvPolynomial Complex

variable {g : ℕ}

def periodic_entire_constancy : Prop :=
  ∀ (g M : ℕ), 0 < M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel_1 Ω →
    ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ), F (z + period_lattice_vector_1 M Ω m) = F z) →
    ∃ c : ℂ, ∀ z, F z = c

def polynomial_differential_relation_1 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel_1 Ω →
    ∀ F : (Fin g → ℂ) → ℂ, Differentiable ℂ F →
    (∀ m z, F (z + period_lattice_vector_1 M Ω m) = theta_term_on_sum_lattice M Ω 1 m z * F z) →
    ∃ a : Der_100 g M → ℂ, ∀ z, F z = ∑ c, a c * the_102 M Ω z c

def theta_section_product_decomposition : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel_1 Ω →
    ∀ (e : ℕ) (F : (Fin g → ℂ) → ℂ), Differentiable ℂ F →
    (∀ m z, F (z + period_lattice_vector_1 M Ω m) = theta_term_on_sum_lattice M Ω (e + 2) m z * F z) →
    ∃ (n : ℕ) (A B : Fin n → (Fin g → ℂ) → ℂ), (∀ i, Differentiable ℂ (A i)) ∧
      (∀ i, Differentiable ℂ (B i)) ∧
      (∀ i m z, A i (z + period_lattice_vector_1 M Ω m) = theta_term_on_sum_lattice M Ω 1 m z * A i z) ∧
      (∀ i m z, B i (z + period_lattice_vector_1 M Ω m) = theta_term_on_sum_lattice M Ω (e + 1) m z * B i z) ∧
      ∀ z, F z = ∑ i, A i z * B i z

def polynomial_differential_condition : Prop :=
  periodic_entire_constancy → polynomial_differential_relation_1 → theta_section_product_decomposition → polynomial_derivative_bound_4

end w_arith.AbelianHeights_1
