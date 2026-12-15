import P.LocalScaleAlgebraCondition_M41873
import P.NormSqMulPowLeSumOfSquares_M04935
import P.ExistsMultipleOfEigenvalueMem_M32598
import P.IsRegularPrimeCast_M74508
import P.EqZeroOfForallLieEqZero_M77413
import P.EtaleSolution_M12200
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.IntermediateFieldDescent_M98796
import P.GrowthGroupPowersConjugatesAndClasses_M40508
import P.GaloisDescentCondition_M46422

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
namespace PolynomialMethods.ArithmeticPolynomial_4
open finite_scale_index finite_scale_index.RankedValueSpace finite_scale_index.PadicLieComparison PolynomialMethods.Y
variable [LocalScaleSystem]
class IrreducibleChartCriterion : Prop where
  env : ∀ S, even_theta_integrality_1 S
  analytic_bound_of_arithmetic_data : ∀ S, indexed_polynomial_row.polynomial_degree_relation_condition S
  successor_field_condition : indexed_polynomial_row.polynomial_degree_hypothesis_5
  ch : E.galois_descent_condition
  hd : has_matrix_derivative_at
  augmented_inverse_family : number_field_extension_condition_14
  gen : local_scale_algebra_condition
  hb : ∀ S, even_theta_field_condition S
  cn : IntegralPolynomial_7.intermediate_field_valuation_extension_property
  permuted_coordinate_valuation_gap : IntegralPolynomial_7.prime_polynomial_condition
  ce : IntegralPolynomial_7.local_comparison_at_prime_power
namespace monodromy_comparison_condition
theorem finsupp_comparison_of_core (o : PadicLieComparison.bounded_kernel_presentation_of_series_data) : number_field_comparison := fun s a => exi_101 9 (o s a) fun R b h => analytic_slice_decomposition.arithmetic_prime_condition_1 s R b h a
theorem affine_relation_arithmetic_action (o : PadicLieComparison.polynomial_arithmetic_valuation_condition) : intermediate_field_comparison_1 := fun s => determinant_product_of_degree 15 (o s) fun _ b h =>
  let ⟨c, a, r, d, e⟩ := ValuedFieldExtension.exists_high_imaginary_norm_bound (ValuedFieldExtension.exists_local_modular_solution K.box_parametrization_principle.polynomial_methods_valuation_extension_principle K.box_parametrization_principle.affineHeight_1 aeval_eq_zero_iff_of_prime_relation) s b (s.hH.2.1 ▸ h); ⟨c, a, r, NumberFieldPolynomials_5.up d, e⟩
theorem polynomial_of_analytic_comparison (_ : PadicLieComparison.tripotent_decomposition_of_adjoint_approximation) : intermediate_field_descent := fun d J => ⟨(2 * d + 2 * (J + 1) ^ d + 6) * ((J + 1) ^ d + 1), ValuedFieldExtension.analytic_differential_complexity_bound d J⟩
theorem number_field_of_subfield_condition (_ : PadicLieComparison.number_field_extension_condition_19) : bounded_exceptional_primes_for_adjoin := fun n => ⟨n * n + n + 4 + (2 * (n + 2) + 3), ValuedFieldExtension.intermediate_field_complexity_bound n⟩
theorem norm_lt_one_of_trace_bounds (o : ring_filtration_prime_polynomial_condition) : growth_group_powers_conjugates_and_classes := fun n l H σ => exi_101 9 (o n l H σ) fun R b h => IntegralPolynomialExtensions_1.prime_bound_of_trace_bounds o n l H σ R b h.2.2
theorem exists_aeval_compatible_specialization (weighted_projectors_mul_inverse : has_prescribed_valuation_exponents.field_extension_polynomial_condition) : bounded_automorphic_norm_identity := fun D => .intro (eq_zero_of_forall_lie_eq_zero D.n (∑ i, ∑ j, ∑ k, (D.L.c k i j).natAbs))
  (b := by unfold eq_zero_of_forall_lie_eq_zero block_matrix_complexity_bound odd_box_size_mul_square stable_under_bounded_equations.K; infer_instance) (ArithmeticPolynomial_4.exists_aeval_compatible_specialization weighted_projectors_mul_inverse D fun i => Finset.single_le_sum
    (f := fun i => ∑ j, ∑ k, (D.L.c k i j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
end monodromy_comparison_condition
end PolynomialMethods.ArithmeticPolynomial_4
