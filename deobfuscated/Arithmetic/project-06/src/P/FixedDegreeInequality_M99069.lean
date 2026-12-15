import P.ExistsAlgClosedValuationExtension_M27266
import P.ExponentGrowth_M14770
import P.NumberFieldPrimeConditionHolds_M83097
import P.NumberFieldPolynomialConditionHolds_M76813
import P.PrimeConditionOverNumberFields_M14290
import P.LocalSubmoduleConditionHolds_M95494
import P.ExistsThresholdForLogBound_M03402
import P.PrimeFieldConditionHolds_M29496
import P.PrimeBoundOverNumberField_M14569
import P.LocalLogHeightSumBound_M37283
import P.InequalityFixedDegree_M46991
import P.NumberFieldPrimeConditionHolds_M09646
import P.ArithmeticMatrixConditionHolds_M88227
import P.ExistsMapOfProjectiveRelations_M49024
import P.PolynomialHeightLePowTwo_M18451

namespace w_arith.AllDegreesForm_1.Bounded_1.CoreDefinitions
open Ari_102 ridout_form_condition

theorem vertex_label_construction : LieFactorIsomorphism.AlmostSuperadditiveObservable := fun F _ _ T s m J hyp one blo_104 =>
  NumberFieldPrimeSets.Bounded_1.prime_level_descent (local_submodule_condition_holds (G.exponent_growth.elim nonempty_dense_rational_places)) NumberFieldPrimeSets.Bounded_1.number_field_prime_condition_holds_5
    EquivariantRadialContraction.prime_condition_for_number_fields
    (prime_condition_over_number_fields number_field_prime_condition_holds_3 number_field_polynomial_condition_holds_16) number_field_prime_condition_holds_6 arithmetic_matrix_condition_holds_1 (prime_bound_over_number_field ExactFibreBounds.prime_field_condition_holds_2)
    NumberFieldPrimeSets.Bounded_1.exists_map_of_projective_relations NumberFieldPrimeSets.Bounded_1.model_lifting_principles_1 F T s m J hyp one (by rwa [NumberFieldPrimeSets.Bounded_1.number_field_size_bound, add_comm])

theorem fixed_degree_inequality : InequalityFixedDegree_1 := fun t F _ _ x h₀ h₁ => by
  have := LieFactorIsomorphism.explicit_arithmetic_approximation_bound vertex_label_construction t F x h₀ h₁
  rwa [LieFactorIsomorphism.hom_congruence_of_trace_nondegenerate, add_comm _ (log_discriminant F)] at this

end w_arith.AllDegreesForm_1.Bounded_1.CoreDefinitions
