import P.PeriodUniformization_M24368

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.H
open MvPolynomial W V K
open PolynomialDifferentials_4 (AnalyticActionHypotheses)

def CentralFixedElement (e c : ℕ) : Prop := ∀ (r Q Q₁ w ν : ℕ) (B : ℝ) (t x : Fin e → ℂ) δ (b : Fin r → ℂ) (F : Subfield ℂ) (E : IntermediateField F ℂ)
  (q : Fin e → MvPolynomial (Fin e) AnalyticActionHypotheses) (g : ℂ), Dual t δ → F = exists_adic_lifting_threshold t ⊔ .closure (.range b) → (∀ i, ArithmeticProjectorData Q t (b i)) → FiniteDimensional F E →
  IsGalois F E → Module.finrank F E ∣ ν → (∀ j, x j ∈ E ∧ ArithmeticProjectorData Q₁ t (x j) ∧ specialize_integer_variables x (q j) ≠ 0 ∧ (q j).totalDegree ≤ Q ∧
    ∀ i, j < i → (q j).degreeOf i = 0) → RationalMatrixFamilyBounds q x B w g →
    (∀ O, polynomial_differentiation_condition_1.valuation_comparison_at_level t O → ((ν * Q.factorial ^ (r + 1)) ^ (e * w) : ℕ) * (g * (Matrix.of fun i j => δ i (x j)).det ^ w) ∈ O) ∧
      hol_101 t 2 (Real.exp B * (Q + Q₁ + 2) ^ (c * w)) (g * (Matrix.of fun i j => δ i (x j)).det ^ w)

end finite_scale_index.polynomial_differential_condition_15.H
