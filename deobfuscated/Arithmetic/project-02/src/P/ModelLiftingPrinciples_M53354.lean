import P.StableLiftResolutionOfSectionFrames_M67546
import P.ExistsBoundAfterMatrixMap_M31356
import P.DerivationExpansionComparison_M73059
import P.FiniteFieldAlgebraCondition_M84583
import P.ValuationTupleCompatible_M45507
import P.CenteredValuationHolds_M59554
import P.ValuationBaseChangeOfOrderOne_M36914
import P.ValuationIntegralOfReduction_M46158
import P.ValuationEqOneOfOffBoundary_M56380
import P.ExistsResidueSpecialization_M67247
import P.ExistsHomogeneousTensorPoly_M89100
import P.PolynomialRelationOfIndependentSubfami_M76410
import P.ValuationOfNonzeroConstantCoeff_M01763
import P.ExistsResidueSpecialization_M81378
import P.SubfieldPropertyOfPolynomialValuation_M48985
import P.IndependentDerivationFrame_M07488
import P.MatrixFinsetAbsValue_M75240
import P.AuxiliaryHypothesisHolds_M69719
import P.ExistsPowerSeriesEvalHom_M84705
import P.MatrixSubextensionBound_M60222
import P.ValueDirectSumGeLogCard_M85291
import P.PrimeValuationFieldCondition_M08572
import P.WeightedInequalityOfDivBound_M67930
import P.FiltrationEstimateOfIndep_M99030
import P.DerivationEvalQuotient_M57449
import P.AdditionFormulaDerivatives_M80495
import P.FiniteDimensionalOfAlgebraicSubextensi_M83514
import P.ExistsValuationAdaptedCoordinates_M13904
import P.ExistsNonzeroWeightedFiber_M30221
import P.NumberFieldExtensionBound_M32636
import P.TrdegUnique_M00545
import P.NumberFieldExtensionValuationCondition_M27410
import P.ExistsLiftOfReduction_M15087
import P.LocallyScaledValuation_M75051
import P.AevalHomogenization_M73012
import P.SpanMaximalIdealIff_M25752
import P.EvalWeightedHomogeneousScale_M90341
import P.CoeffMapAdditive_M76152
import P.PolynomialExpressionBoundMapOfMonomial_M80469
import P.PowMulMemOfSpanMulLe_M79301
import P.ExistsHomogeneousExtension_M44397
import P.CoprimeCurveDegreeCriterion_M19392
import P.ExistsCommonHomogeneousDenominator_M41126
import P.HeightTransferOfProperReduction_M20242
import P.ExistsCommonFieldOfDefinition_M83383
import P.PolynomialEstimateReductionHolds_M56297
import P.ExistsContinuousLinearEquivUniformizat_M86129

open w_arith.V.SchemeSetting_1

namespace w_arith.ValuedFieldExtensions_1

theorem model_lifting_principles_1 : ModelLiftingPrinciples where
  trdeg := finite_field_algebra_condition
  centre := valuation_tuple_compatible
  discrete := centered_valuation_holds
  integral_submodule_inequalities := number_field_condition_of_ideal_valuation
  mem_range_of_mem_all_dvr := valuation_integral_of_reduction
  finiteSupport := number_field_real_condition
  restriction := exists_ring_algebra
  refine := scheme_local_property
  dependent := valued_integral_polynomial_property
  base_condition_10 := base_condition_holds_3
  intermediate_field_condition_67 := number_field_intermediate_valuation_property
  idempotent_fixed_of_congruence := subfield_property_of_polynomial_valuation
  exists_derivation_test_family := integral_extension_condition_holds_1
  expand := matrix_finset_abs_value
  chain := auxiliary_hypothesis_holds_1
  adjoin_ratios_of_span := intermediate_field_matrix_1
  number_field_extension_1 := matrix_subextension_bound
  order := order_of_effective_reduction
  intermediate_field_condition_40 := prime_valuation_field_condition
  intermediate_field_condition_80 := valued_matrix_extension_bound
  prime_valuation_condition_13 := differential_regular_of_subset
  valuation_polynomial_condition_29 := polynomial_valuation_of_finite_set
  intermediate_field_condition_116 := valued_intermediate_number_field_condition
  integer_compatibility := intermediate_field_integer_relation_1
  baseField := relative_polynomial_of_valuation_extension
  subextension_condition := valued_number_field_subextension
  valued_field_algebra_criterion := number_field_extension_bound_19
  number_field_valuation_condition_holds_7 := number_field_projective_criterion
  valuation_condition_of_model_lifting_1 := number_field_extension_valuation_condition
  intermediate_field_valuation_condition_holds_6 := number_field_descent_condition_holds_2
  ideal_condition_3 := exists_compatible_evaluation
  chart_quotient_relations := field_ring_of_polynomials
  simple := integrality_of_polynomial_relation
  intermediate_field_compatibility_3 := intermediate_field_of_polynomial
  definition := polynomial_specialization_holds
  intermediate_field_condition_20 := log_deriv_pullback
  constants := absolute_value_compatibility_of_height_condition
  complex_coordinate_domain := number_field_subfield_condition_holds
  number_field_ideal_condition_21 := ideal_property_of_dedekind
  intermediate_polynomial_condition_2 := polynomial_relation_of_local_data
  transfer := height_transfer_of_proper_reduction
  subfield_hypothesis := number_field_valuation_extension_3
  integer_pair_scale := polynomial_estimate_reduction_holds
  valued_extension_algebra := intermediate_polynomial_field_property

theorem bombieri_lang_conjecture_holds_1 : bombieri_lang_conjecture_12 := (dyadic_derivation_of_model_lifting stable_lift_resolution_of_section_frames model_lifting_principles_1).1

theorem intermediate_polynomial_bound_6 : finite_place_condition_21 := (dyadic_derivation_of_model_lifting stable_lift_resolution_of_section_frames model_lifting_principles_1).2.1

theorem number_field_valuation_extension_property : finite_valuation_of_dense_admissible_vectors := (dyadic_derivation_of_model_lifting stable_lift_resolution_of_section_frames model_lifting_principles_1).2.2.1

theorem valuation_extension_bound_19 : global_number_field_condition_2 := (dyadic_derivation_of_model_lifting stable_lift_resolution_of_section_frames model_lifting_principles_1).2.2.2.1

theorem integer_pair_scale : number_field_polynomial_condition_27 := (dyadic_derivation_of_model_lifting stable_lift_resolution_of_section_frames model_lifting_principles_1).2.2.2.2.1

theorem number_field_valuation_condition_holds_7 : valuation_condition_iff_differential_coordinates := (dyadic_derivation_of_model_lifting stable_lift_resolution_of_section_frames model_lifting_principles_1).2.2.2.2.2.1

theorem valuation_condition_of_model_lifting_1 : number_field_valuation_condition_27 := (dyadic_derivation_of_model_lifting stable_lift_resolution_of_section_frames model_lifting_principles_1).2.2.2.2.2.2.1

theorem valued_extension_algebra : number_field_extension_condition_141 := (dyadic_derivation_of_model_lifting stable_lift_resolution_of_section_frames model_lifting_principles_1).2.2.2.2.2.2.2.1

theorem intermediate_field_valuation_condition_holds_6 : intermediate_field_valuation_hypothesis := (dyadic_derivation_of_model_lifting stable_lift_resolution_of_section_frames model_lifting_principles_1).2.2.2.2.2.2.2.2.1

theorem valued_field_algebra_criterion : derivation_det_integral_valuation_condition := (dyadic_derivation_of_model_lifting stable_lift_resolution_of_section_frames model_lifting_principles_1).2.2.2.2.2.2.2.2.2

theorem intermediate_field_valuation_estimate_2 : projective_valuation_condition_5 :=
  have chain := auxiliary_hypothesis_holds_1 stable_lift_resolution_of_section_frames.differentials
  have exists_derivation_test_family := integral_extension_condition_holds_1 stable_lift_resolution_of_section_frames.differentials stable_lift_resolution_of_section_frames.generate
  field_extension_of_polynomial_and_ideal_bounds stable_lift_resolution_of_section_frames.differentials chain
    (valued_matrix_extension_bound centered_valuation_holds
      (valuation_integral_of_reduction stable_lift_resolution_of_section_frames.PolynomialCoefficients_11 stable_lift_resolution_of_section_frames.prime_ideal_condition_3 stable_lift_resolution_of_section_frames.ideal_valuation_condition_6) exists_derivation_test_family matrix_finset_abs_value
      (matrix_subextension_bound stable_lift_resolution_of_section_frames.differentials chain) (order_of_effective_reduction valued_integral_polynomial_property) (prime_valuation_field_condition centered_valuation_holds))
    valued_field_algebra_criterion
    (number_field_valuation_extension_3 (log_deriv_pullback finite_field_algebra_condition (integrality_of_polynomial_relation stable_lift_resolution_of_section_frames.parameters field_ring_of_polynomials)
      (intermediate_field_of_polynomial exists_derivation_test_family exists_compatible_evaluation field_ring_of_polynomials) polynomial_specialization_holds) absolute_value_compatibility_of_height_condition number_field_subfield_condition_holds)
    ideal_property_of_dedekind

theorem derivation_condition_iff (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (h : Nonempty (ProjectiveImageCriterion L K)) :
    not_ramification_condition_of_place L K ↔ dyadic_derivation_condition.bombieri_lang_bound_1 L K := (valuation_condition_of_model_lifting_1 L K h).1

theorem adjoin_condition_of_liftable_tuple (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (t u x y : K)
    (h : is_rational_affine_slice.LiftableKernelTuple L t u x y) : intermediate_field_ramification_condition (IntermediateField.adjoin L {t}) := by
  refine intermediate_field_valuation_condition_holds_6 L K t (h.2.1.transcendental 0) fun O hO => is_rational_affine_slice.valuation_field_property_1 K O t u 1 x y 1 ?_
    (Or.inr one_ne_zero) (Or.inr (Or.inr one_ne_zero)) h.2.2
  have h₁ := (O.valuation_le_one_iff _).2 (hO 6)
  have h₂ := (O.valuation_le_one_iff _).2 (hO 6⁻¹)
  have h₃ : O.valuation (algebraMap L K 6) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (by norm_num))
  rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 h₃)] at h₂
  simpa only [map_ofNat] using le_antisymm h₁ h₂

end w_arith.ValuedFieldExtensions_1
