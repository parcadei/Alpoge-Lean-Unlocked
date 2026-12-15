import P.GaloisRigidEquationsOfEmbeddingParamet_M48400
import P.ExistsPositiveTraceRatio_M89270
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open W (valuative_differential_condition bounded_presentation_embedding)
open MvPolynomial (eval) in
def multivariate_specialization_condition_2 : Prop := ∀ g, PolynomialMethods.FiniteVariableFamily.ThresholdIndexedPath (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 56) (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds g) fun M => ∀ (D : IsHypersurfacePresentation) r τ B q p b 𝒥 Γ Y d, 0 < b → 0 < p → valuative_differential_condition D → IterateGrowthBounds (g := g) D 1 r τ B q →
  EvenAutomorphicFunctionConditions D 1 τ p b 𝒥 → analytic_polynomial_bound_3 g M b → Sig_100 D Γ Y → FilteredValuationUnit D 1 τ (fun _ => Γ) D.X d → let z := fun y => SiegelGeometry.number_field_evaluation_estimate (M * (3 * d)) (τ y)
  analytic_charts_on_homogeneous_zero_locus D.X z (W.differential_anticommutes_with_action D) ∧ ∀ k f, FilteredRationalSection D Γ 1 (p * k) f → W.Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧
    ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
theorem multivariate_specialization_condition_2.padic_complex_valuation_partial_deriv : multivariate_specialization_condition_2  → homogeneous_quotient_representation_condition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance multivariate_specialization_condition_2.coe : Coe (multivariate_specialization_condition_2 ) (homogeneous_quotient_representation_condition ) := ⟨multivariate_specialization_condition_2.padic_complex_valuation_partial_deriv⟩
end finite_scale_index.polynomial_differentiation_condition_1.U
