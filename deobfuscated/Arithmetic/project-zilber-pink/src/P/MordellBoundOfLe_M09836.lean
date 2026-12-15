module
public import P.NumberFieldPolynomialBound_M81247

@[expose] public section

noncomputable section
namespace w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition
open Polynomial NumberField Height Module w_arith.quadratic_field_conjugate_height_bound.Frame

def mordell_bound_of_le {F : Type} [Field F] [NumberField F] (M : ℕ) (f : F[X]) (t : F) : ℝ :=
  number_field_polynomial_height (C (f.eval t)⁻¹ * reflect M (taylor t f))

def polynomial_absolute_size {F : Type} [Field F] (w : AbsoluteValue F ℝ) (g : F[X]) : ℝ :=
  ⨆ i : Fin (g.natDegree - 1), w ((taylor_neg_next_coeff_div_nat_degree g).coeff (g.natDegree - (i + 2))) ^ ((1 : ℝ) / ((i : ℝ) + 2))

def absolute_value_hypothesis_2 : Prop := ∀ N a : ℕ, 1 ≤ N → 1 ≤ a → ∀ (F : Type) [Field F] [NumberField F] (f : F[X]),
  f.Separable → (f.natDegree = a * N ∨ f.natDegree + 1 = a * N) → ∀ s₁ s₂ s₃ : F,
    s₁ ∈ bounded_polynomial_values N f → s₂ ∈ bounded_polynomial_values N f → s₃ ∈ bounded_polynomial_values N f →
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
        ∃ (g : F[X]) (γ : Matrix (Fin 2) (Fin 2) F) (c : F), γ.det ≠ 0 ∧ c ≠ 0 ∧
          matrix_transform_polynomial (a * N) γ f = C (c ^ N) * g ∧ g.Monic ∧ g.natDegree = a * N ∧ g.Separable ∧
            number_field_polynomial_height g = mordell_bound_of_le (a * N) f s₁ ∧
            ∃ φ : F → F, Set.InjOn φ (bounded_polynomial_values N f \ {s₁}) ∧ φ s₂ = 0 ∧ φ s₃ = 1 ∧
              ∀ t ∈ bounded_polynomial_values N f, t ≠ s₁ →
                φ t ∈ bounded_polynomial_values N g ∧ point_height g (φ t) = mordell_bound_of_le (a * N) f t

end w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition
