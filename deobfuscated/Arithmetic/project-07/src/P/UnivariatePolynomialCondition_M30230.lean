module
public import P.PolynomialIndexSpace_M56757

@[expose] public section

noncomputable section
namespace w_arith.quadratic_field_conjugate_height_bound.Frame.DifferentialMatrixModel
open Polynomial NumberField Height Module

open Classical in
def univariate_polynomial_condition : Prop := ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin M → F), (polynomial_of_coefficients b).Separable →
    (∑ᶠ w : FinitePlace F, if PointTransferHypotheses N (polynomial_of_coefficients b) w then 0 else Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
      C * (∑ j, logHeight₁ (b j) + finrank ℚ F)

def number_field_polynomial_condition_205 : Prop := ∀ M N : ℕ, 1 ≤ N → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (b : Fin M → F)
  (t y : F), y ^ N = (polynomial_of_coefficients b).eval t →
    logHeight₁ y ≤ M * logHeight₁ t + ∑ j, logHeight₁ (b j) + C * finrank ℚ F

end w_arith.quadratic_field_conjugate_height_bound.Frame.DifferentialMatrixModel
