module
public import P.IntegralIntegerConditionOfField_M67725
public import P.IntegralSubmoduleConditionOfPair_M83615
public import P.BaseChangeNonZeroDivisor_M87506
public import P.PolynomialBoundOfMatrixEstimate_M46669
public import P.MonicThetaRelationForDivergence_M19684
public import P.IntegralPolynomialCondition_M27880
public import P.LocalizedPrincipalIdealEqSpan_M55042
public import P.IntegralPolynomialSubmoduleCondition_M75208
public import P.FiniteSubmoduleCondition_M55844
public import P.AevalSmulOfIsHomogeneous_M80592
public import P.BoundedFrameOfValuationEq_M65067
public import P.IntAevalInjectiveOfAlgebraicIndependen_M32986
public import P.FiniteDomainExtensionFractionField_M05138
public import P.IntegralIntegerCriterion_M61028
public import P.IntegralSubmoduleCriterion_M22419
public import P.Conductor_M46541
public import P.IntegerIntegralityCondition_M68536
public import P.MaximalIdealDivisibilityCondition_M30207
public import P.RingRegularityCriterion_M45568
public import P.NumVarsLeMaximalHeight_M04358
public import P.PolynomialIdealRingCondition_M65230
public import P.PrimeSubmoduleCondition_M81577
public import P.IdealRingCriterion_M67902
public import P.IdealFieldCriterion_M48568
public import P.ExistsCommonDenominatorMvPolynomial_M01752
public import P.MemFunctionalRelationIdealIff_M70624
public import P.IdealRingCriterion_M52211
public import P.PolynomialSubmoduleCriterion_M21054

@[expose] public section

namespace w_arith.AbelianHeights_1.dedekind_fiber

theorem integral_arithmetic_identity : integer_integral_condition :=
  integral_integer_condition_of_field field_ring_criterion
    integral_integer_criterion_2

theorem matrix_ideal_ring_condition_1 : ideal_polynomial_condition_1 :=
  ideal_ring_condition_of_pair polynomial_ideal_ring_condition
    ideal_ring_criterion_1

theorem integral_ideal_condition_3 : height_eq_one_of_associated_prime_principal :=
  integral_ideal_condition_of_pair integral_ideal_condition_11
    integral_ideal_criterion_2

theorem dedekind_fiber_ideal_condition : regular_element_in_span_mod_principal :=
  integral_ideal_of_submodule_bounds integral_ideal_condition_3 prime_submodule_condition_1
    finite_submodule_condition_2

theorem matrix_ideal_ring_condition : integral_ideal_extension_condition :=
  matrix_ideal_condition_of_ring ideal_ring_criterion ring_regularity_criterion

theorem two_le_height_of_prime_over_mapped_ideal : prime_height_ge_two_of_dimension_gap :=
  integral_ideal_of_polynomial_conditions polynomial_expression_property integer_integrality_condition
    integral_polynomial_condition_58 integral_polynomial_submodule_condition

theorem matrix_integral_submodule_condition : integral_submodule_condition_2 :=
  integral_submodule_condition_of_pair integral_submodule_criterion_1
    integral_submodule_property

theorem matrix_algebra_condition : ideal_height_condition_2 :=
  fun D R _ _ _ _ _ => CoordinateRings.exists_flat_localization D R

theorem matrix_ring_algebra_criterion : ideal_norm_condition_32 :=
  fun D _ _ _ _ _ _ _ hg => CoordinateRings.base_change_non_zero_divisor (A := D) hg

theorem scalar_algebra_condition : ideal_transfer_condition :=
  fun D _ _ _ _ _ _ _ h => CoordinateRings.weakly_regular_sequence_base_change (A := D) h

theorem ideal_field_estimate : field_ideal_condition_2 :=
  ideal_field_of_scalar_algebra matrix_algebra_condition matrix_ring_algebra_criterion scalar_algebra_condition
    ideal_field_criterion_1

theorem matrix_ideal_field_condition : tensor_algebra_descent_of_denominators :=
  ideal_field_of_ideal_ring ideal_field_estimate matrix_ideal_ring_condition

theorem exists_integrally_closed_polynomial_quotient : exists_integrally_closed_polynomial_quotient_1 :=
  integral_multivariate_polynomial_criterion_1 integral_arithmetic_identity
    (integral_polynomial_condition_holds integral_arithmetic_identity polynomial_submodule_criterion_2)

theorem polynomial_condition_of_matrix_function_bound (g M : ℕ) (ε : Type) [Finite ε] (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ)
    (h_mem_747 : ε → ℕ) (hA : matrix_function_bound_1 g M E h_mem_747) : integral_period_condition g M :=
  polynomial_bound_of_matrix_estimate finite_matrix_condition_65 continuous_integral_property exists_integrally_closed_polynomial_quotient g M ε
    E h_mem_747 hA

theorem abelian_height_bound_of_polynomial_bound (h : monic_theta_relation_for_divergence) : w_arith.AbelianHeights_1.arithmetic_matrix_condition_6 :=
  polynomial_lifting_condition_holds h

end w_arith.AbelianHeights_1.dedekind_fiber
