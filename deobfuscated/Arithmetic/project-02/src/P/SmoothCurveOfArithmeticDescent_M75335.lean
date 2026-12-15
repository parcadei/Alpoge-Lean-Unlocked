import P.LocalizedIndicatorWeightSubEq_M44120
import P.ExistsCountableCompatibleExtension_M59399
import P.EvalWeightedHomogeneousScale_M05991
import P.ValuationBoundOfSubmoduleExponents_M82191
import P.MatrixBoundsOfEntrywiseApprox_M59771
import P.CartierOfMonomialFormula_M20582
import P.ArithmeticGrowthOfGeneralPosition_M36880
import P.ExistsDerivationValueOfNeZero_M84733
import P.LocalBoundMatrixImage_M34184
import P.SubmoduleGrowthOfGradedWords_M99014
import P.FieldConditionOfPolynomialHypotheses_M42808
import P.NumberFieldValuationOfValuedField_M05821
import P.ValuationResultOfNumberFieldConditions_M47172
import P.SubspaceDegreeOfExtendedValuations_M73802
import P.SeparatesSubsetsOfSubspaceDegree_M30415
import P.ValuationComparisonOfLinearForms_M17579
import P.InterfieldBoundOfValuedPolynomial_M80346
import P.EvalWeightedHomogeneousScale_M79244
import P.RationalFunctionsTakeValuesCompSpec_M67760
import P.ExistsValuationAdaptedCoordinates_M93309
import P.MaxEntryValuationLtInverseBound_M62353
import P.EventuallyConstantAdjoinOfUltralimit_M86093

namespace w_arith.UniformTestBounds
open separates_subsets

theorem smooth_curve_of_arithmetic_descent (h : ArithmeticDescentHypotheses) : SmoothCurve_1.sharp_mordell_height_condition :=
  have h0 : ValuationPrerequisites := ⟨h⟩
  have h1 : UniformBasisHypotheses := ⟨h0, uniform_basis_bound_of_valuation h0⟩
  have h2 : ZetaHypotheses := ⟨h1, sharp_mordell_bounds_of_abs_value_and_growth h1⟩
  have h3 : SubmoduleExponentHypotheses := ⟨h2, exponential_condition_of_zeta h2⟩
  have h4 : FiniteValuationHypotheses := ⟨h3, valuation_bound_of_submodule_exponents h3⟩
  have h5 : CompatibleValuationTuples := ⟨h4, valuation_tuple_of_finite_hypotheses h4⟩
  have abv_100 : GeneralPositionHypotheses := ⟨h5, cartier_of_monomial_formula h5⟩
  have h7 : FiniteNumberFieldData := ⟨abv_100, arithmetic_growth_of_general_position abv_100⟩
  have h_loc_9582 : LogarithmicValuationHypotheses := ⟨h7, convex_chart_polynomial_theorem h7⟩
  have h_loc_102 : ValuativeSpanBounds := ⟨h_loc_9582, valuation_bounds_of_extension h_loc_9582⟩
  have hlo_156 : PolynomialAbsoluteValueHypotheses := ⟨h_loc_102, submodule_growth_of_graded_words h_loc_102⟩
  have h_loc_5274 : ValuedFieldHypotheses := ⟨hlo_156, field_condition_of_polynomial_hypotheses hlo_156⟩
  have h12 : NumberFieldValuationConditions := ⟨h_loc_5274, number_field_valuation_of_valued_field h_loc_5274⟩
  have h13 : ExtendedValuationHypotheses := ⟨h12, valuation_result_of_number_field_conditions h12⟩
  have h_le_3817 : SubspaceDegreeHypotheses := ⟨h13, subspace_degree_of_extended_valuations h13⟩
  have h_lt_190 : FiniteIntermediateFieldHypotheses := ⟨h_le_3817, separates_subsets_of_subspace_degree h_le_3817⟩
  have h_lt_382 : ValuedPolynomialHypotheses := ⟨h_lt_190, polynomial_relation_of_finite_intermediate_fields h_lt_190⟩
  have h_loc_7572 : IntermediateFieldSpanBounds := ⟨h_lt_382, interfield_bound_of_valued_polynomial h_lt_382⟩
  have h_le_5742 : BoundedAbsoluteValueData := ⟨h_loc_7572, finite_span_bounds_of_intermediate_field h_loc_7572⟩
  have h_loc_4145 : ContinuousMeasureHypotheses := ⟨h_le_5742, invariant_pair_of_bounded_absolute_value h_le_5742⟩
  have h_le_6587 : FieldValuationCompatibility := ⟨h_loc_4145, valuation_bound_of_continuous_measure h_loc_4145⟩
  have h21 : HomogeneousSpanBounds := ⟨h_le_6587, valuation_compatibility_consequence h_le_6587⟩
  local_valuation_transfer_of_bounds h21

end w_arith.UniformTestBounds
