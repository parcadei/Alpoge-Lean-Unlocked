import P.ExplicitInequalitiesAndArithmeticGeome_M80760
import P.InvProductPosAndLeInvMulPow_M14425
import P.IsAlgebraicAdjoinOfAlgOfSize_M02798
import P.PolynomialCostLeIterate_M40201
import P.ExistsEliminationSubinterval_M07737
import P.NumberFieldIntermediateFieldCriterion_M32000
import P.PrimeSpecializationOfUniformizer_M93127
import P.FiniteParameterConditionMono_M68652
import P.BoundOfDisjointPrimeSupports_M31591
import P.NumberFieldTowerCriterion_M31157
import P.EvalTwoOptionEquivLeftEqAeval_M04732
import P.ExistsSumMulOfMemGen_M07413
import P.EffectiveFormBoundMono_M10376
import P.NumberFieldIntermediateFieldCriterion_M45532
import P.LogCeilExpLe_M71554
import P.PlacewiseAbsoluteValueBoundHolds_M44473

namespace w_arith.ExtensionMatrices

open w_arith.V.EffectiveForm_1

theorem model_lifting_principles_1 : ModelLiftingPrinciples :=
  ⟨number_field_extension_condition_147, number_field_tower_condition_10, embedding_approximation_1, number_field_intermediate_extension_bound, placewise_absolute_value_bound_holds, number_field_tower_criterion_1,
    number_field_extension_property_5, integral_intermediate_field_bound, number_field_intermediate_field_criterion_4, exceptional_height_reduction, number_field_extension_criterion_7, number_field_intermediate_field_criterion_1,
    arithmetic_geometry_reduction_4, linear_independence_of_height_conditions⟩

theorem uniform_bound_of_galois_measure : ExplicitInequalities_1 := explicit_inequalities_and_arithmetic_geometry model_lifting_principles_1

theorem lie_bracket_zero_of_generators : number_field_estimate (jump_1 const) :=
  have lift : ∀ G, Num_100 G → Lift G (jump_1 G) := fun _ h => ⟨h, h.iterate_pow_le_jump (i := 1) (by norm_num)⟩
  explicit_bounds _ _ (lift _ (Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1.computability_principle_1.1.prime_power_window_iterate_jump_1 4)) uniform_bound_of_galois_measure.2.2.1

end w_arith.ExtensionMatrices
