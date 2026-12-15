import P.SharpAbcReduction_M93555
import P.PackingBoundLePowTwo_M42443
import P.ScaledMinorFormula_M94037
import P.ArithmeticEliminationConditionHolds_M45618
import P.EvalSumVariablesEqSupportSum_M35309
import P.SmallRangeSpecialization_M47097
import P.ExistsIntegralDenominatorEqFinprod_M06455
import P.ExistsBranchedFibersAndPullback_M94264
import P.ExistsNormalizedGenericPoint_M15604
import P.HeightBoundOfLocalBounds_M51922
import P.IterateLeSizeAddMul_M88603

namespace ExplicitBounds_1.NumberFieldPolynomials_7.ProjectiveKobayashiChain
open NumberFieldPolynomials_7.dedekind_domain_field_condition_2 NumberFieldPolynomials_7.FiltrationBreakpoints

theorem tangent_matrix_conditions : TangentMatrixConditions where
  integer := absolute_value_comparison_condition_holds_1
  witt_transform_of_linear_independent := trace_bound_reduction_holds
  simple := exists_algebraic_relation
  specializes_to_endomorphism_polynomial := arithmetic_elimination_condition_holds
  relation := arithmetic_coeff_bound
  height := exists_polynomial_witness_3
  mono := arithmetic_polynomial_condition_holds_5
  differential_family_estimate_2 := arithmetic_polynomial_bound_holds_4
  presentation_relation := number_field_polynomial_condition_holds_18
  step := iterate_weight_profile_1
  exists_supported_symplectic_reduction := polynomial_relation_of_witt_and_dedekind
  bound := logarithmic_polynomial_criterion

theorem sharp_inequality_of_arithmetic_bounds (exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds) (gate : ∀ a, arithmetic_polynomial_bound_3 a (hom_congruence_of_trace_nondegenerate a 8))
    (symbols : bounded_directional_polynomial_tests)
    (exists_supported_symplectic_reduction : IntegralPolynomialModel.is_number_ring_bound IntegralPolynomialModel.is_number_ring_bound.integral_extension_bound_5) (zero :
        IntegralPolynomialModel.growth_function_condition_1 IntegralPolynomialModel.number_field_integrality_bound) :
    (∀ d n : ℕ, AbcStatement_1.SharpInequalityAt_1 d (1 / (n + 1)) (dedekind_domain_field_condition_2.sharp_abc_all_degrees d n)) ∧ AbcStatement_1.polynomial_specialization_condition_8 :=
  sharp_abc_reduction tangent_matrix_conditions exists_bihomogeneous_coordinates gate symbols exists_supported_symplectic_reduction zero IntegralPolynomialModel.dedekind_norm_condition_holds_2

end ExplicitBounds_1.NumberFieldPolynomials_7.ProjectiveKobayashiChain
