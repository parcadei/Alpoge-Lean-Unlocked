import P.ExistsAlgClosedValuationExtension_M27266
import P.PrimeConditionOverNumberFields_M03921
import P.ExistsThresholdForLogBound_M72686
import P.PrimeFieldConditionHolds_M57077
import P.PrimeBoundOverNumberField_M42603
import P.NumberFieldPrimeConditionHolds_M39612
import P.FiniteSupportCriterion_M96868
import P.ExistsMapOfProjectiveRelations_M86846
import P.PolynomialCostLeIterate_M11723
import P.BihomogeneousComplexityBounds_M40798

namespace w_arith.RelativeForm_1
open Ari_102 w_arith.AllDegreesForm_1

theorem arithmetic_polynomial_condition_holds_3 : uniform_lie_factor_polynomial_bounds :=
  fun _ _ hn hb => LieFactorIsomorphism.polynomial_degree_height_estimate (fun F _ _ T s m J hyp one blo_104 =>
  NumberFieldPrimeSets.Bounded_1.prime_level_descent (local_submodule_condition_holds (G.exponent_growth.elim nonempty_dense_rational_places))
      NumberFieldPrimeSets.Bounded_1.number_field_prime_condition_holds_5
    EquivariantRadialContraction.prime_condition_for_number_fields
    (prime_condition_over_number_fields number_field_prime_condition_holds_3 number_field_polynomial_condition_holds_16) number_field_prime_condition_holds_6 arithmetic_matrix_condition_holds_1
        (prime_bound_over_number_field ExactFibreBounds.prime_field_condition_holds_2)
    NumberFieldPrimeSets.Bounded_1.exists_map_of_projective_relations NumberFieldPrimeSets.Bounded_1.model_lifting_principles_1 F T s m J hyp one
        (by rwa [NumberFieldPrimeSets.Bounded_1.number_field_size_bound, add_comm])) hn hb

end w_arith.RelativeForm_1
