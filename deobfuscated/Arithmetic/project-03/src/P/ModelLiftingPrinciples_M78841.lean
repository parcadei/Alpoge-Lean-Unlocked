import P.PolynomialIdealRelationMono_M12818
import P.BoundedPolynomialPresentation_M34677
import P.EffectiveFormBoundMono_M58177
import P.BoundedRenameOfLe_M43481
import P.IntegralExtensionCondition_M81304
import P.LeLiftOfLeIterate_M19198
import P.EffectiveFormBoundMono_M12087
import P.EffectiveFormBoundMono_M37666
import P.EffectiveFormBoundMono_M21509
import P.PeriodSeriesRelation_M63214
import P.EffectiveFormBoundMono_M85991
import P.EffectiveFormBoundMono_M95936
import P.EffectiveFormBoundMono_M75277
import P.EffectiveFormBoundMono_M61453
import P.MapAevalInt_M35336
import P.DvdDerivativeSqMulRadical_M89490
import P.MonomialEqProductOfPowers_M16375
import P.LeLiftOfLeIterate_M55397
import P.MemWeightFiltrationMono_M15120
import P.MemWeightFiltrationMono_M06818
import P.EffectiveFormBoundMono_M40246
import P.BoundedOfLift_M67732
import P.MemWeightFiltrationMono_M45184
import P.IntegralPolynomialHeightBound_M64619
import P.EffectiveFormBoundMono_M33787
import P.LogCeilExpLe_M09170
import P.EffectiveFormBoundMono_M13062
import P.MemWeightFiltrationMono_M51213
import P.EvalUniversalCoeffZero_M62505
import P.MapAevalInt_M09051
import P.OneMemWeightFiltration_M96846
import P.EvVariable_M56835
import P.ValuativeRankOneBounds_M18325
import P.Jump_M35996
import P.UniformParameterBoundsMono_M24045
import P.IntegerInvariantNonneg_M70423
import P.SpecializedMonomialCoefficientHouseBou_M40631
import P.LeIterateOfPrimePowerWindow_M16095
import P.ArithmeticPolynomialRelationHolds_M59761
import P.ZeroFamilyAdmissible_M37779
import P.BlockSizeSpec_M62478
import P.ModularSizeMulLe_M66370
import P.NumberFieldPolynomialBoundHolds_M93010
import P.GrowthDuality_M77097

namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open w_arith w_arith.V w_arith.V.EffectiveForm_1

theorem model_lifting_principles_1 : ModelLiftingPrinciples where
  exists_bihomogeneous_coordinates := polynomial_presentation_property
  house := is_adapted_family.number_field_polynomial_bound_holds_6
  growth_duality_hypotheses_of_size_bounds := growth_duality
  witt_variable_renaming_of_polynomial_bounds := is_adapted_family.witt_variable_renaming_of_polynomial_bounds is_adapted_family.number_field_polynomial_bound_holds_6 is_adapted_family.arithmetic_polynomial_relation_holds_1
  denominator := is_adapted_family.auxiliary_mv_polynomial is_adapted_family.number_field_polynomial_bound_holds_6
  dual := symplectic_matrix_criterion
  wide := FiniteIndexData.polynomial_height_condition_verified_1
  specialize := FiniteIndexData.number_field_polynomial_condition_of_lift_3
  integer_ring_data := FiniteIndexData.polynomial_point_condition_holds_1
  merge := FiniteIndexData.arithmetic_polynomial_relation_holds
  power := multivariate_polynomial_result
  extract := finite_field_principle
  root := integral_extension_condition_49
  arithmetic_polynomial_condition_18 := finite_polynomial_condition_9
  determinant := polynomial_vanishing_of_elimination_and_factors
  compatibility_condition_25 := polynomial_compatibility_holds
  transfer := polynomial_core_hypothesis
  integral_coordinate_specialization := polynomial_transfer_result
  step := fixed_degree_polynomial_transfer_holds
  exists_chart_for_parameter_fiber := polynomial_reduction_result_1
  effective_form_of_lift := polynomial_growth_transfer_principle
  projection := polynomial_extension_condition_8
  components := polynomial_section_principle
  simple := valuation_polynomial_condition_25
  reduced := multivariate_polynomial_relation_4
  specializes_to_endomorphism_polynomial := polynomial_system_size_bound
  retraction := (polynomial_condition_of_matrix_vanishing polynomial_weight_property multivariate_polynomial_lift_criterion polynomial_substitution_condition_19 polynomial_submodule_condition multivariate_polynomial_condition_19 weighted_polynomial_condition_9)
  one := multivariate_polynomial_condition_8
  zero := number_field_valuation_bound_34
  normal := multivariate_polynomial_property_22
  kill := polynomial_family_bound_holds
  algebra := polynomial_section_elimination
  diagonal := integral_polynomial_height_bound
  integral := number_field_polynomial_property_37
  point := number_field_polynomial_condition_208

theorem sevenfold_jump_bound :
    polynomial_system_local_height_estimate (jump_1^[7] (baseBound_1 E.constantZero_1 blockSize_1)) :=
  arithmetic_bound_of_evaluation_bounds model_lifting_principles_1 (section_field_1 E.constantZero_1 blockSize_1 zero_family_admissible block_size_spec).1
    (section_field_1 E.constantZero_1 blockSize_1 zero_family_admissible block_size_spec).2

theorem polynomial_bound_of_iterated_jump :
    place_selection_height_lt_div (jump_1^[8] (baseBound_1 E.constantZero_1 blockSize_1)) :=
  polynomial_bound_of_iterated_jump_1 model_lifting_principles_1 (section_field_1 E.constantZero_1 blockSize_1 zero_family_admissible block_size_spec).1
    (section_field_1 E.constantZero_1 blockSize_1 zero_family_admissible block_size_spec).2

theorem scalar_extension_polynomial_condition :
    w_arith.scalar_extension_condition_1.padic_number_field_polynomial_condition :=
  number_field_polynomial_condition_207 is_adapted_family.number_field_polynomial_bound_holds_6 _ (lift_iterated_jump polynomial_presentation_property
    (section_field_1 E.constantZero_1 blockSize_1 zero_family_admissible block_size_spec).1 7 0).2.1 sevenfold_jump_bound

end w_arith.scalar_extension_condition_1.EffectiveForm_1
