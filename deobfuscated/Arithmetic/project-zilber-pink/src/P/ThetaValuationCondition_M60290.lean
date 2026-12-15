import P.CutOutInWeight_M59887
import P.FieldRangeLeOfRatiosGenerate_M06243
import P.GradedWittAction_M80413

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor
open finite_scale_index.analytic_on_complex_ball (has_normalized_inverse_data)

def theta_valuation_condition : Prop := ∀ (D : IsHypersurfacePresentation) Γ (M : ℕ), 0 < M → D.norm_kronecker_eq_mul M ≤ Γ → Γ ≤ D.norm_kronecker_eq_mul 1 → ∃ (r k : ℕ) (u : complex_coordinate_condition D.n ℝ → Fin r → ℂ),
  SeparatingLiftFamily D Γ k u ∧ (∀ i, has_normalized_inverse_data D k fun y => u y i) ∧ ∀ y, D.complex_matrix_function_condition y → ∀ i j, IsAlgebraic ℚ (u y i / u y j)
def theta_valuation_of_analytic_differential : Prop := RationalMatrixAlgebraConditions → analytic_on_complex_ball.smooth_continuity_condition_2 → H.theta_exponential_bounds → F.polynomial_elimination_condition_11 → Nonempty DerivationEmbeddingInvariance → theta_valuation_condition

end finite_scale_index.WeightedAutomorphyFactor
