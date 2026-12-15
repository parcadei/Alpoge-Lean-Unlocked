import P.SubmoduleLimitModel_M50531
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M34262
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
open MeasureTheory Filter Topology RealInnerProductSpace
section
variable (D : IsHypersurfacePresentation) {r : ℕ} [Fact r.Prime]
end
def divisor_orbit_reciprocal_sum_bound : Prop := uniform_presentation_condition (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 32)) (Sₜ := PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily.top) fun c D X => ∃ (p : ℕ → complex_coordinate_condition D.n ℝ) (m : ℕ → ℕ), (∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ i, 0 < m i ∧ SubspaceDivisorData D 1 (arithmeticAction_1 γ y) (p i)) ∧
  (∀ i, p i ∈ D.X ∧ ∀ y, SubspaceDivisorData D 1 y (p i) → m i ≤ {γ ∈ D.norm_kronecker_eq_mul 3 | SubspaceDivisorData D c (arithmeticAction_1 γ y) (p i)}.encard) ∧
    ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ (X + 2) ^ c
theorem divisor_orbit_reciprocal_sum_bound.padic_complex_valuation_partial_deriv : divisor_orbit_reciprocal_sum_bound  → padic_complex_absolute_value_condition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance divisor_orbit_reciprocal_sum_bound.coe : Coe (divisor_orbit_reciprocal_sum_bound ) (padic_complex_absolute_value_condition ) := ⟨divisor_orbit_reciprocal_sum_bound.padic_complex_valuation_partial_deriv⟩
end finite_scale_index.polynomial_differentiation_condition_1
