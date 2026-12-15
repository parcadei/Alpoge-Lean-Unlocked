import P.SharpAbcReduction_M33243
import P.PackingBoundLePowTwo_M91724
import P.ScaledMinorFormula_M93299
import P.NatPowLePowOfLe_M39201
import P.ArithmeticEliminationConditionHolds_M81913
import P.EvalSumVariablesEqSupportSum_M73270
import P.SmallRangeSpecialization_M79339
import P.ExistsIntegralDenominatorEqFinprod_M60909
import P.ExistsBranchedFibersAndPullback_M28795
import P.ExistsNormalizedGenericPoint_M57377
import P.HeightBoundOfLocalBounds_M05207
import P.IterateLeSizeAddMul_M49288

namespace w_arith.Variants_1.PrimeFamilyCompatibility.ProjectiveKobayashiChain
open w_arith.One w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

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

theorem sharp_inequality_of_arithmetic_bounds (exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds) (gate : ∀ a, arithmetic_polynomial_bound_3 a (hom_congruence_of_trace_nondegenerate a 8)) (symbols : bounded_directional_polynomial_tests)
    (exists_supported_symplectic_reduction : is_number_ring_bound polynomial_relation_condition_1.integral_extension_bound_5) (zero : growth_function_condition_1 number_field_integrality_bound) :
    (∀ d n : ℕ, AbcStatement_1.SharpInequalityAt_1 d (1 / (n + 1)) (sharp_abc_all_degrees d n)) ∧ AbcStatement_1.polynomial_specialization_condition_8 :=
  sharp_abc_reduction tangent_matrix_conditions exists_bihomogeneous_coordinates gate symbols exists_supported_symplectic_reduction zero dedekind_norm_condition_holds_2

end w_arith.Variants_1.PrimeFamilyCompatibility.ProjectiveKobayashiChain
