import P.InvProductPosAndLeInvMulPow_M84763

noncomputable section

open NumberField Module Polynomial

namespace w_arith.PolynomialLinearAlgebra_1

def exceptional_place_bound : Prop := ∀ d : ℕ, 3 ≤ d → ∃ B : ℝ, ∀ M : ℝ, ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : ℚ[X])
  (α : Fin d → E), Function.Injective α ∧ f.map (algebraMap ℚ E) = ∏ i, (X - C (α i)) ∧ {w | ¬ iterated_derivative_bound f w}.Finite ∧
    M ≤ vector_height α / finrank ℚ E ∧ finite_place_set_weight {w | ¬ iterated_derivative_bound f w} ≤ vector_height α / finrank ℚ E + B

def bounded_bad_places_discriminant : Prop := ∀ d : ℕ, 3 ≤ d → ∃ B : ℝ, ∀ M : ℝ, ∃ (F E : Type) (_ : Field F) (_ : NumberField F)
  (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (f : F[X]) (α : Fin d → E), finrank ℚ F ≤ d ∧
    Function.Injective α ∧ f.map (algebraMap F E) = ∏ i, (X - C (α i)) ∧ {w | ¬ iterated_derivative_bound f w}.Finite ∧
    M ≤ vector_height α / finrank F E ∧ finite_place_set_weight {w | ¬ iterated_derivative_bound f w} ≤ B ∧
    Real.log |(NumberField.discr F : ℝ)| ≤ vector_height α / finrank F E + B

def odd_degree_large_discriminant_root_gap : Prop := ∀ d : ℕ, 3 ≤ d → Odd d → ∃ B : ℝ, ∀ M : ℝ, ∃ f : ℤ[X], f.Monic ∧ f.natDegree = d ∧
  M ≤ |(f.discr : ℝ)| ∧ ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, |(f.discr : ℝ)| ≤ B * ‖α - β‖

def odd_degree_root_approximation : Prop := ∀ d : ℕ, 3 ≤ d → Odd d → ∃ B : ℝ, ∀ M : ℝ, ∃ f : ℤ[X], f.natDegree = d ∧ M ≤ |(f.discr : ℝ)| ∧
  ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, ∃ q : ℚ, aeval q f ≠ 0 ∧ ‖α - q‖ ≤ ‖α - β‖ ∧
    size f * q.den ≤ B * |(f.discr : ℝ)| ∧ ‖α - q‖ * (|(f.discr : ℝ)| * (q.den : ℝ) ^ 2) ≤ B

end w_arith.PolynomialLinearAlgebra_1
