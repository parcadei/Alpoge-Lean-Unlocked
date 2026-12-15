import P.MemOfMemAdjoin_M87209
import P.FiniteSetBoundReductionHolds_M00280
import P.NormalLevelIterationBound_M49303
import P.AlgebraMapMemOfGeneratorMem_M87852
import P.ExistsCenterOfProper_M73950
import P.GeometricValuationBound_M68838
import P.KerResidueMapEqMaximalIdeal_M72653
import P.HomCongruenceOfTraceNondegenerate_M42915
import P.LinearIndependentOfLocalMatrix_M09976
import P.Constants_M59092
import P.AlgebraMapMemOfGeneratorMem_M69506
import P.ValuationSupportBound_M57074
import P.SchemeValuationApproximation_M14478
import P.DerivationsCompatibleUnderMap_M74449
import P.ExistsNonzeroMaximalMinor_M05264
import P.AbsoluteValueExtensionLaws_M08817
import P.ValuationProductConditionHolds_M66622
import P.QuadraticFormScaling_M70984
import P.ValuationComparisonHolds_M53362
import P.ValuativeIndependence_M91988
import P.PlaceCompatibilityHolds_M83589
import P.FormalRelationOfSectionGerm_M58586
import P.ValuationReductionCriterion_M21800
import P.SemilinearDegreeTransfer_M13087
import P.SchemeConditionHolds_M88600
import P.ExistsTracePolynomial_M00905
import P.HomogeneousIdealLinearSpecialization_M69610
import P.GoodReduction_M62853
import P.LocalNormBound_M86148
import P.DerivationVanishesOfEmptySupport_M80057
import P.HeightMap_M74131
import P.PolynomialEliminationConditionHolds_M26822
import P.ExistsUnitInColumn_M77908
import P.DerivationVanishesOnBaseField_M84208
import P.DerivationVanishesOnBaseField_M60355
import P.NumberFieldExtensionProperty_M99271
import P.ExteriorPowerMatrixAction_M63490
import P.PlaceNatCastEqPadicPow_M53899
import P.BoundIndex_M81472
import P.HeightInductionHypotheses_M73434
import P.HeightApproximationConditionHolds_M64442

namespace w_arith.V.number_field_polynomial_2
open w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.Variants_1 w_arith.Variants_1.PrimeFamilyCompatibility

theorem height_induction_hypotheses : HeightInductionHypotheses :=
  have s := DifferentialMatrixModel.bihomogeneous_height_bounds core_criterion_2
  { core_criterion_2 := core_criterion_2
    bounded := bombieri_lang_height_conjecture_holds_1
    parameters := bound_index.parameters
    exists_finsupp_finite_place_exponents := weighted_order_bound.Moc_101.finite_places_above
    exists_complementary_rank_minor := One.arithmetic_abs_bound_holds
    minpoly := EffectiveHeightBounds.Moc_101.number_field_minpoly_criterion_1
    adelic_height := has_negligible_height.height_approximation_condition_holds
    quot := s.height
    tangent := PrimeFamilyCompatibility.polynomial_relation_condition_1.polynomial_elimination_condition_holds_9
    root := s.root }

open w_arith.MonotoneChainCompleteness

theorem absolute_value_duality_laws : AbsoluteValueDualityLaws :=
  have basis := finite_place_bound_holds_1 scheme_condition_holds
  { exists_finsupp_finite_place_exponents := absolute_value_extension_laws_1
    dual := valuation_support_bound scheme_valuation_approximation intermediate_field_condition_holds_1 FieldExtensionData.valuation_compatibility_holds_1
    valuation_implication := fun h => h valuation_center_exists scheme_valuation_approximation number_field_extension_condition_holds
      (exists_integral_plucker_multiple geometric_valuation_bound basis field_matrix_estimate)
      (locally_integral (local_degree_estimate_1 local_bound_holds formally_smooth_derivation_extension_holds adic_derivation_extends
        good_reduction exists_unit_derivation_minor) geometric_valuation_bound basis ramification_property
        scheme_valuation_approximation field_matrix_estimate) }

theorem finite_set_conditions_of_core (h : vojta_bound_and_conjecture) : finite_arithmetic_condition_2 ∧ finite_arithmetic_family_condition ∧ finite_arithmetic_bound := by
  have atlas := arithmetic_valuation_condition_holds_4 number_field_extension_property_6 exists_affine_generators scheme_condition_holds
    (finite_place_bound_holds_1 scheme_condition_holds)
  have poly := place_compatibility_holds absolute_value_extension_laws_1
  have of := valuation_product_condition_holds absolute_value_extension_laws_1 atlas
    (finite_set_bound_reduction_holds (valuative_independence valuation_comparison_holds_1 exists_trace_polynomial) atlas absolute_value_duality_laws.dual
      valuation_center_exists) absolute_value_duality_laws.dual scheme_valuation_approximation number_field_extension_condition_holds poly
    (valuation_extension_condition_holds_5 absolute_value_extension_laws_1 poly clear_local_denominators) local_arithmetic_condition_holds _ h.2
  have pr := valuation_reduction_criterion absolute_value_extension_laws_1 (local_norm_bound_1 absolute_value_extension_laws_1) local_arithmetic_condition_holds
    (local_degree absolute_value_extension_laws_1)
  have height_bound_of_log_estimate := (of _).1 h.1
  exact ⟨height_bound_of_log_estimate, pr.1 height_bound_of_log_estimate⟩

end w_arith.V.number_field_polynomial_2
