import P.LieRepresentationOfAdjointGeneration_M35830
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M34262
import P.PadicComplexValuationPartialDeriv_M20282
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix Complex
open W hiding has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open MeasureTheory Metric
section
variable (D : IsHypersurfacePresentation)
end
def bounded_presentation_induction (h_arg_2719 : ℕ) (Sₜ : PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily) (P : ℕ → IsHypersurfacePresentation → Prop) : Prop := ∀ n, PolynomialMethods.FiniteVariableFamily.determinant_product_equations ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n).eve_100 (Sₜ)) h_arg_2719 PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (c : ℕ) => 0 < c ∧ ∀ D : IsHypersurfacePresentation, D.n ≤ n → P c D
def bounded_presentation_pair_estimates : Prop := bounded_presentation_induction (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 8)) (Sₜ := PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily.top) fun c D => ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < lie_representation_of_adjoint_generation D x y ∧ lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x / c) ≤ 1 ∧
  1 ≤ lie_representation_of_adjoint_generation D x y * (1 + deriv_div_sub_of_eigenvectors D y x) ^ c ∧ (∀ v, quadratic_forms_eq_sum_embeddings D x v ≤ (1 + √(deriv_div_sub_of_eigenvectors D y x)) ^ c * quadratic_forms_eq_sum_embeddings D y v) ∧
  (∀ T : ℝ, (∀ v, quadratic_forms_eq_sum_embeddings D x v ≤ T * quadratic_forms_eq_sum_embeddings D y v) → 0 ≤ T → deriv_div_sub_of_eigenvectors D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.exists_exponential_summability y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (deriv_div_sub_of_eigenvectors D y x) ∧ quadratic_forms_eq_sum_embeddings D y y ≤ c ∧
  ∀ v w, quadratic_forms_eq_sum_embeddings D y (ad D.L ℝ v *ᵥ w) ≤ quadratic_forms_eq_sum_embeddings D y v * quadratic_forms_eq_sum_embeddings D y w ∧ (v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ w) ^ 2 ≤ quadratic_forms_eq_sum_embeddings D y v * quadratic_forms_eq_sum_embeddings D y w
theorem bounded_presentation_pair_estimates.padic_complex_valuation_partial_deriv : bounded_presentation_pair_estimates  → finite_fiber_closure  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance bounded_presentation_pair_estimates.coe : Coe (bounded_presentation_pair_estimates ) (finite_fiber_closure ) := ⟨bounded_presentation_pair_estimates.padic_complex_valuation_partial_deriv⟩
def matrix_measure_condition_3 : Prop := bounded_presentation_induction (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 8)) (Sₜ := PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily.top) fun c D => ∀ t y, PositiveTraceInvolution D t y → ∃ d ≤ differential_anticommutes_with_action D, (t = 1 → d = differential_anticommutes_with_action D) ∧ ∃ β χ, ScaledLaurentMonomialData c D t y (d := d) β χ
theorem matrix_measure_condition_3.padic_complex_valuation_partial_deriv : matrix_measure_condition_3  → scale_dominance_valuation_extension  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance matrix_measure_condition_3.coe : Coe (matrix_measure_condition_3 ) (scale_dominance_valuation_extension ) := ⟨matrix_measure_condition_3.padic_complex_valuation_partial_deriv⟩
def matrix_measure_condition_6 : Prop := zilber_pink_height_conjecture → bounded_presentation_pair_estimates → matrix_measure_condition_3 → complex_matrix_condition_8
def measurable_matrix_condition : Prop := bounded_presentation_induction (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 16)) (Sₜ := PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily.top) fun c D => ∀ (δ R : ℝ) (k : ℕ) (s : Finset (complex_coordinate_condition D.n ℝ)), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 → 0 ≤ R → c ≤ k →
  (∀ y ∈ s, y ∈ D.X ∧ R ≤ deriv_div_sub_of_eigenvectors D x y ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ deriv_div_sub_of_eigenvectors D y y') →
    ∑ y ∈ s, √(lie_representation_of_adjoint_generation D x y ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem measurable_matrix_condition.padic_complex_valuation_partial_deriv : measurable_matrix_condition  → differential_growth_condition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance measurable_matrix_condition.coe : Coe (measurable_matrix_condition ) (differential_growth_condition ) := ⟨measurable_matrix_condition.padic_complex_valuation_partial_deriv⟩
def matrix_measure_bound : Prop := zilber_pink_height_conjecture → bounded_presentation_pair_estimates → differential_measure_condition → measurable_matrix_condition
def measure_family_condition : Prop := uniform_presentation_condition (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 8)) (Sₜ := PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily.top) fun c D X => ∀ (M Z : ℕ) y, WronskianValuationBounds D Z y → (∃ P : matrix_transformation_group D.n, ∀ i, quadratic_forms_eq_sum_embeddings D y (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (P.1ᵀ i))) ≤ (X + Z + 2) ^ c) ∧
  ∀ γ ∈ D.norm_kronecker_eq_mul M, γ ≠ 1 → 3 ∣ M → 1 ≤ (X + Z + 2) ^ c * deriv_div_sub_of_eigenvectors D y (arithmeticAction_1 γ y) ∧ M ≤ (X + Z + 2) ^ c * (1 + deriv_div_sub_of_eigenvectors D y (arithmeticAction_1 γ y)) ^ c
theorem measure_family_condition.padic_complex_valuation_partial_deriv : measure_family_condition  → adjoint_differential_measure_condition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance measure_family_condition.coe : Coe (measure_family_condition ) (adjoint_differential_measure_condition ) := ⟨measure_family_condition.padic_complex_valuation_partial_deriv⟩
def eigenvector_summability : Prop := zilber_pink_height_conjecture → bounded_presentation_pair_estimates → measurable_matrix_condition → measure_family_condition → multivariate_polynomial_coefficient_condition
def matrix_measure_condition_1 : Prop := uniform_presentation_condition (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 8)) (Sₜ := PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily.top) fun c D X => IsField (Algebra.adjoin ℚ (matrix_sequence_congruence D)) ∧ ∃ S : Set (transform_compatible D.n ℤ),
  (Submodule.span ℚ (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le '' S) : Set (transform_compatible D.n ℚ)) = matrix_sequence_congruence D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    quadratic_forms_eq_sum_embeddings D y (ω.map Int.cast *ᵥ v) ≤ (X + 2) ^ c * quadratic_forms_eq_sum_embeddings D y v
theorem matrix_measure_condition_1.padic_complex_valuation_partial_deriv : matrix_measure_condition_1  → measure_differentiability_condition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance matrix_measure_condition_1.coe : Coe (matrix_measure_condition_1 ) (measure_differentiability_condition ) := ⟨matrix_measure_condition_1.padic_complex_valuation_partial_deriv⟩
end finite_scale_index.polynomial_differentiation_condition_1
