import P.IsIntegralOfPrimeLocalTests_M50111
import P.ExistsPositiveTraceRatio_M89270
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.W
open Matrix Complex Filter Topology
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition sum_100)
variable (D : IsHypersurfacePresentation)
def complex_matrix_condition_8 : Prop := ∀ n, PolynomialMethods.FiniteVariableFamily.determinant_product_equations (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 16) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ D : IsHypersurfacePresentation, D.n ≤ n → ∀ t k f (r : ℝ), differential_height_family_condition D t → t * t = 1 → D.DifferentiablePointGerm f → 0 < k → 0 ≤ r →
  (∀ y ∈ ThetaLevelHypotheses D t, isi_100 D k f y ≤ 1) → ∀ x ∈ ThetaLevelHypotheses D t, ∀ y ∈ ThetaLevelHypotheses D t, SubspaceDivisorData D r x y → |isi_100 D k f x - isi_100 D k f y| ≤ c * k * r
theorem complex_matrix_condition_8.padic_complex_valuation_partial_deriv : complex_matrix_condition_8  → analytic_lipschitz_on_inner_domain  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance complex_matrix_condition_8.coe : Coe (complex_matrix_condition_8 ) (analytic_lipschitz_on_inner_domain ) := ⟨complex_matrix_condition_8.padic_complex_valuation_partial_deriv⟩
end finite_scale_index.W
