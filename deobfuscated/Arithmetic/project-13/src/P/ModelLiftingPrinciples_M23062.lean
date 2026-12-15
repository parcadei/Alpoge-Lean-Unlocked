import P.ModelLiftingPrinciples_M71211
import P.EvVariable_M04846
import P.PackingBoundLePowTwo_M92837
import P.LeIterateSuccOfLePow_M78713
import P.HeightBoundConstOfBounded_M40260
import P.MvPolynomialTotalDegreeMapLe_M65102
import P.IndicatorTransformAtSix_M61397
import P.PowSubPowMemWeightFiltration_M28866
import P.EffectiveFormBoundMono_M77598
import P.GradedWittAction_M49165
import P.Closed_M71315
import P.WeightEqSumCoordinates_M84748
import P.PrimeFiniteCriterion_M79257
import P.WittLevelRepresentationBound_M32109
import P.ProdPowAddSingle_M22825
import P.OneLeLogarithmicFieldHeight_M88864
import P.UniformAbsoluteValueBound_M09920
import P.EvalNestedClearDenominators_M04107
import P.EffectiveFormBoundMono_M44300
import P.EffectiveFormBoundMono_M70845
import P.LieWordHeightNonneg_M12149

namespace w_arith.FixedDegree_1

theorem model_lifting_principles_1 : ModelLiftingPrinciples where
  tangent_finrank_eq_trdeg_of_adjoin_eq_top := witt_complexity_transfer_holds
  algebra := arithmetic_polynomial_system_holds
  wide := symplectic_polynomial_condition_holds
  truncated_geometric_transform := arithmetic_generator_condition_holds
  input := arithmetic_polynomial_bound_13
  chain := arithmetic_relation_condition_holds
  witt_auxiliary_polynomial_of_char_p := polynomial_arithmetic_condition_holds_1
  specialize_option_vars := specialize_option_vars
  linear := auxiliary_matrix_exists
  inverse := polynomial_complexity_condition_holds
  eq_zero_of_grid_vanishing := polynomial_vanishing_hypothesis_holds
  exists_universal_chart_overlap := multivariate_polynomial_hypothesis_holds_1
  normal := polynomial_reduction_condition_holds_2
  exists_chart_for_parameter_fiber := polynomial_lifting_condition_holds_2
  matrix_entry_poly := polynomial_atlas_condition_holds_2
  finite_encoding_criterion := polynomial_substitution_condition_holds_4
  exists_uniform_bound_of_induction := number_field_absolute_value_condition_holds_2
  plain := place_absolute_value_condition_holds_1
  kinds := absolute_value_product_condition
  absolute_value_condition_70 := uniform_absolute_value_bound_4
  decomposition := adjoint_grading_decomposition
  exists_bounded_multiplicities := fixed_degree_place_criterion_holds
  small := number_field_abs_condition_holds
  step := relative_abc_fixed_degree_reduction_holds
  exists_supported_symplectic_reduction := polynomial_relation_of_witt_and_dedekind

theorem number_field_absolute_value_condition_holds : rank_one_number_field_absolute_value_condition := absolute_value_condition_of_model_lifting model_lifting_principles_1

theorem relative_abc_fixed_degree : AbcRelativeFixedDegree_1 := abc_relative_fixed_degree model_lifting_principles_1

theorem sharp_fixed_degree_inequality : SharpInequalityFixedDegree_1 := sharp_inequality_of_relative_abc relative_abc_fixed_degree

end w_arith.FixedDegree_1
