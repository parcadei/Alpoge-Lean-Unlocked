import P.EtaleSolutionProductRatio_M67947
import P.CentralFixedElement_M11648

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.H
open MvPolynomial W
open PolynomialDifferentials_4 (AnalyticActionHypotheses)

def number_field_absolute_value_bound_1 : Prop := ∀ e n, ∃ c : ℕ, ∀ (κ : Type) [Fintype κ] ω (j : Fin e → κ) o o' q (Q w : ℕ) (B : ℝ), Fintype.card κ ≤ n →
  BoundedTranscendenceData ω j o o' q Q w B → ∃ d, d ≠ 0 ∧ BoundedAlgebraicInteger ((Q + B + 2) ^ c) d ∧ RationalMatrixFamilyBounds q (ω ∘ j) ((Q + B + 2) ^ c) w (d * (ω o / ω o'))
def siegel_family_number_field_valuation_condition_1 : Prop := ∀ e, ∃ c, CentralFixedElement e c

end finite_scale_index.polynomial_differential_condition_15.H
