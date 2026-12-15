import P.MatrixConditionOfDifferentiability_M75364
import P.AckFourSuccAddThree_M76961
import P.NaturalBoundPrinciple_M78318
import P.GenusPolyLeDoubleExp_M78648
import P.SummableAndTsumGeometricNatAbs_M86806
import P.RatCastMatrixMul_M68968
import P.ComplexMatrixBoundConditionHolds_M39561
import P.ThetaValueRegularOnSiegel_M08297
import P.ThetaPhaseTransformation_M74758
import P.LatticeExponentialBound_M91444
import P.UniformAuxiliaryBound_M14228
import P.SummableAndTsumGeometricNatAbs_M75201
import P.ComplexMatrixModularCriterion_M83507
import P.ComplexMatrixProperty_M01574
import P.LcmLeMul_M41389
import P.AuxiliaryConditionHolds_M17757
import P.FactorialLeTwoPowSquare_M30330
import P.NaturalGrowthBound_M43324
import P.UniformBoundOfParameterBounds_M00741
import P.ComplexMatrixCriterion_M51991


namespace w_arith.AbelianHeights_1

theorem complex_matrix_result : complex_matrix_condition_6 :=
  complex_matrix_condition_of_bound complex_matrix_criterion

theorem complex_matrix_property_3 : uniform_coordinate_condition_double_level :=
  matrix_condition_of_group complex_matrix_condition_holds_1
    uniform_coordinate_condition_at_double_level

theorem coordinate_condition_four :
    ∀ g : ℕ, 0 < 4 ∧ RealPolynomialCoordinates.uniform_coordinate_condition_1 g 2 4 :=
  continuous_matrix_condition_four complex_matrix_condition_holds_1
    uniform_coordinate_condition_at_double_level

theorem complex_matrix_of_differentiability (hInj : finite_matrix_condition_6)
    (hnz : uniformization_differentiability_condition) : complex_matrix_hypothesis :=
  matrix_condition_of_differentiability complex_matrix_regularity complex_matrix_modular_criterion
    complex_matrix_property complex_matrix_bound_condition_holds hInj hnz

theorem matrix_group_condition_twelve (hInj : finite_matrix_condition_6)
    (hnz : uniformization_differentiability_condition) :
    ∀ g : ℕ, 0 < 12 ∧ RealPolynomialCoordinates.coordinate_bound_condition g 12 :=
  matrix_group_condition_twelve_1 complex_matrix_regularity complex_matrix_modular_criterion
    complex_matrix_property complex_matrix_bound_condition_holds hInj hnz

theorem arithmetic_spec : auxiliary_dimension_and_growth_bounds :=
  matrix_criterion_of_auxiliary_bounds natural_number_estimate natural_bound_principle lattice_exponential_bound
    auxiliary_condition_holds_1 finite_gaussian_bound gaussian_sum_estimate
    exponential_dimension_bound real_exponential_estimate_1 uniform_auxiliary_bound
    core_property_1 natural_growth_bound core_condition_18

end w_arith.AbelianHeights_1

