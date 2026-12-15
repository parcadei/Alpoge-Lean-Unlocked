import P.ExistsIntermediateFieldWithIndepGenera_M29043
import P.ExistsPositiveTraceRatio_M89270
import P.ModularDivisibilityEstimate_M37947
import P.PadicComplexValuationPartialDeriv_M72725
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.MinimalPolynomial_2
open Matrix NormedSpace int_102 finite_scale_index.L finite_scale_index.analytic_matrix_data.MatrixNorms Module
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence valuative_differential_condition BoundedCentralizerWitness Pair bounded_presentation_embedding determinant_product_equations)
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings ModularDivisibilityData)
open polynomial_differentiation_condition_1.A
open NumberFieldLinearAlgebra (exists_bounded_integer_kernel_generators mem_fixed_kernel_iff rank_eq_rank_mul_add_kernel_finrank homogeneous_gluing_base_change exists_ring_maps_with_nilpotent_images exp_pair_mem_1 aeval_pair_mem_1)
section
variable {m m₀ : ℕ} {𝔅 : Subalgebra ℚ (transform_compatible m₀ ℚ)} (κ : 𝔅 →ₐ[ℚ] transform_compatible m ℚ) (a P : transform_compatible m ℝ) {x : transform_compatible m₀ ℝ} {y : transform_compatible m ℝ}
variable {κ a P}
end
variable {D : IsHypersurfacePresentation} {m : ℕ} {ρ : Fin D.n → transform_compatible m ℚ} {ψ a : transform_compatible m ℚ} {z : transform_compatible m ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {e : Fin 2 → transform_compatible m ℚ} {y : complex_coordinate_condition D.n ℝ}
theorem finite_minpoly_of_modular_matrix (pos : signed_level_modular_matrix_condition) : rank_le_product_rank_add_minpoly_degree := modular_divisibility_estimate pos
end finite_scale_index.is_adjoint_weight_basis.MinimalPolynomial_2
