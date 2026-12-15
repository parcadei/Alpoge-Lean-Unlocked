import P.DifferentialIntegrality_M03930
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M34262
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis
open Matrix Complex
open W hiding affine_embedding_principle has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open polynomial_differentiation_condition_1 hiding differential_integrality_property cocharacter_analytic_continuation differential_integrality_condition_2 even_theta_independence polynomial_filtration_condition_2 weighted_pullback_formula
open scoped Classical
def matrix_submodule_condition : Prop := bounded_coordinate_family (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 48)) (Sₜ := PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily.top) fun c D X _ t => ∀ B k₀, (X + 2) ^ c ≤ k₀ → ∃ u₀, polynomial_family_relation D (D.norm_kronecker_eq_mul 3) k₀ u₀ ∧ (∀ y ∈ D.X, isi_100 D k₀ u₀ y ≤ 1) ∧
  ∀ Γ Y k f (C : ℝ) i l, Sig_100 D Γ Y → AffineLieMorphism D B (t i) l → FilteredRationalSection D Γ l k f → (∃ C', ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D (k₀ + k) (u₀ * f) y ≤ C') ∧
    (0 < k → IsLUB (isi_100 D k f '' ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) C → ∃ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l),
      C ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ c) * isi_100 D (k₀ + k) (u₀ * f) y)
theorem matrix_submodule_condition.padic_complex_valuation_partial_deriv : matrix_submodule_condition  → integral_derivative_condition_1  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance matrix_submodule_condition.coe : Coe (matrix_submodule_condition ) (integral_derivative_condition_1 ) := ⟨matrix_submodule_condition.padic_complex_valuation_partial_deriv⟩
def matrix_submodule_condition_8 : Prop := bounded_coordinate_family (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 16)) (Sₜ := PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily.top) fun c D X y t => ContainsSpecialLinear_1 D ∧ WronskianValuationBounds D ((X + 2) ^ c) y ∧ (∀ v ∈ D.pp y, (∀ i, aeval_eq_zero_iff_of_prime_relation (t i) v = -v) → v = 0) ∧
  ∀ i, D.OrderedFamilyIso D (t i) ∧ t i * t i = 1 ∧ aeval_eq_zero_iff_of_prime_relation (t i) y = y ∧ (∃ P ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (complex_coordinate_condition D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = 0 ∧ ∀ v ∈ D.pp y, aeval_eq_zero_iff_of_prime_relation (t i) v = v →
      ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥) ∧ ∀ B l, AffineLieMorphism D B (t i) l → D.OrderedFamilyIso D l ∧ l * l = 1 ∧ rational_matrix_bound_2 ((X + B + 2) ^ c) l
theorem matrix_submodule_condition_8.padic_complex_valuation_partial_deriv : matrix_submodule_condition_8  → integral_differentiability_condition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance matrix_submodule_condition_8.coe : Coe (matrix_submodule_condition_8 ) (integral_differentiability_condition ) := ⟨matrix_submodule_condition_8.padic_complex_valuation_partial_deriv⟩
def inverse_and_action_bound_transfer : Prop := uniform_presentation_condition (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 8)) (Sₜ := PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily.top) fun c D X => ∀ B α y T, D.OrderedFamilyIso D α → rational_matrix_bound_2 B α → differential_height_family_condition D (bifiltration_and_deriv_compatibility_of_over α) ∧ D.OrderedFamilyIso D α⁻¹ ∧ rational_matrix_bound_2 ((X + B + 2) ^ c) α⁻¹ ∧
  (WronskianValuationBounds D T y → WronskianValuationBounds D ((X + B + T + 2) ^ c) (aeval_eq_zero_iff_of_prime_relation α y)) ∧ (GermExpressionBound D T y → GermExpressionBound D ((X + B + T + 2) ^ c) (aeval_eq_zero_iff_of_prime_relation α y)) ∧
    (B = 1 → rational_matrix_bound_2 1 α⁻¹ → (WronskianValuationBounds D T y → WronskianValuationBounds D T (aeval_eq_zero_iff_of_prime_relation α y)) ∧ (GermExpressionBound D T y → GermExpressionBound D T (aeval_eq_zero_iff_of_prime_relation α y)))
theorem inverse_and_action_bound_transfer.padic_complex_valuation_partial_deriv : inverse_and_action_bound_transfer  → differential_integrality_condition_3  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance inverse_and_action_bound_transfer.coe : Coe (inverse_and_action_bound_transfer ) (differential_integrality_condition_3 ) := ⟨inverse_and_action_bound_transfer.padic_complex_valuation_partial_deriv⟩
end finite_scale_index.is_adjoint_weight_basis
