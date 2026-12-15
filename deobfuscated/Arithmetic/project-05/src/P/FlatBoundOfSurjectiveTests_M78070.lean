import P.PrimeIdealBoundZero_M61731
import P.IdealComplexityFieldBound_M45581
import P.PrimeMatrixConditionOfAux_M96907
import P.BinaryExponentsSumEqDegree_M66907
import P.SpecializationWeightEstimate_M49714
import P.SevenIndexWeightEvaluation_M81662
import P.ExpBoundOfScaleSeparation_M40461
import P.ExistsAlgebraicPoint_M85026
import P.TotalDegreeMulVarsLeTwo_M27552
import P.IntegerInvariantNonneg_M35003
import P.MapRationalShadowEstimate_M87386
import P.IntCastIsUnit_M98991
import P.EvalWittVariable_M44760

namespace w_arith.ridout_form_condition

theorem flat_bound_of_surjective_tests : PoleBoundData :=
  number_field_specialization_condition_12 arithmetic_degree_estimate finite_polynomial_family_bound exists_algebraic_point polynomial_size_majorant auxiliary_coefficient_bound_2 witt_vector_evaluation_formula witt_specialization_exists number_field_prime_condition_36

theorem matrix_coordinate_polynomial_bound {B blockSize_1 matrix_coordinate_polynomial_of_nondegenerate kf : ℕ → ℕ} {s q : ℕ} (hB : polynomial_bound_condition B) (hO : block_size_condition blockSize_1)
    (hc : prime_sequence_growth q s matrix_coordinate_polynomial_of_nondegenerate kf) (hq : 3 ≤ q) (d t : ℕ) :
    prime_ideal_bound_condition_2 d q (1 / (t + 1)) (matrix_block_bound combined_polynomial_bound_1 B blockSize_1 s matrix_coordinate_polynomial_of_nondegenerate kf d q t) :=
  finite_parameter_bound_of_pole_data flat_bound_of_surjective_tests ideal_complexity_field_bound NaturalScalarFamilyCondition.prime_matrix_condition_of_aux witt_linear_factorization exists_algebraic_point hB hO hc hq d t

end w_arith.ridout_form_condition
