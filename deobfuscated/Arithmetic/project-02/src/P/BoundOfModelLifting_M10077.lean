import P.ExistsAlgClosedValuationExtension_M27266
import P.ExponentGrowth_M14770
import P.NumberFieldPrimeConditionHolds_M83097
import P.NumberFieldPolynomialConditionHolds_M76813
import P.PrimeConditionOverNumberFields_M14290
import P.LocalSubmoduleConditionHolds_M95494
import P.ExistsThresholdForLogBound_M03402
import P.PrimeFieldConditionHolds_M29496
import P.PrimeBoundOverNumberField_M14569
import P.NumberFieldPrimeConditionHolds_M09646
import P.NormalLevelSubgroup_M15581
import P.BoundOfAlmostSuperadditivity_M33428

namespace w_arith.Flat
open Ari_102 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

theorem bound_of_model_lifting (ring : dedekind_ideal_condition_4) (abelian_height_galois_bound : dedekind_specialization_condition_2) (frame : exists_bounded_divisible_integral_family) (basis : integral_local_model_condition)
    (h_arg_14413 : arithmetic_matrix_condition_4) (exists_map_of_projective_relations : Bounded_1.NormalLevelSubgroup) (model_lifting_principles_1 : Bounded_1.ModelLiftingPrinciples) : natural_number_condition :=
  bound_of_almost_superadditivity ring fun F _ _ T s m J hyp one blo_104 =>
    Bounded_1.prime_level_descent (local_submodule_condition_holds (G.exponent_growth.elim nonempty_dense_rational_places)) Bounded_1.number_field_prime_condition_holds_5 EquivariantRadialContraction.prime_condition_for_number_fields
      (prime_condition_over_number_fields number_field_prime_condition_holds_3 number_field_polynomial_condition_holds_16) ring abelian_height_galois_bound frame basis h_arg_14413 (prime_bound_over_number_field ExactFibreBounds.prime_field_condition_holds_2)
      exists_map_of_projective_relations model_lifting_principles_1 F T s m J hyp one (LieFactorIsomorphism.number_field_height_bound_iff.1 blo_104)

end w_arith.Flat
