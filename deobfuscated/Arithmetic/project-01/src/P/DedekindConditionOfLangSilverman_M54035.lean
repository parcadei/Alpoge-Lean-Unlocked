module
public import P.FieldConditionOfIntegralHeightBounds_M25005
public import P.PeriodRelationIdealPrime_M46425
public import P.GaloisExtensionProperty_M79074
public import P.StableUnderBaseChangedEndomorphism_M99292
public import P.CardComplexEmbeddingsOverBase_M59853
public import P.DedekindNumberFieldTheorem_M68756
public import P.DedekindLocalConditionHolds_M02187
public import P.HeightOnePrimeProperty_M95233
public import P.IntegralIntegerConditionHolds_M28082
public import P.BasicOpenAlgebraMapCompatible_M96284
public import P.HasStrictFderivAtOfHolomorphicOnOpen_M17379
public import P.CoordinatePullbackSum_M93089
public import P.GeometricDifferentialCriterion_M86280
public import P.SectionValueRestrict_M46792
public import P.ExistsChartForParameterFiber_M76601
public import P.NumberFieldIntermediateFieldProperty_M57824
public import P.IntegralFrameRootEstimate_M11642
public import P.DedekindNumberFieldCondition_M75326
public import P.IsDomainComplexTensorAffineSections_M20859
public import P.SchemeMorphismOfSchemeConditions_M88039
public import P.LocalInverseOfStrictDerivative_M97418
public import P.GeometricLinearIndependence_M86885
public import P.GeometricDifferentialContinuity_M63867

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

theorem dedekind_condition_of_lang_silverman (hθ : lang_silverman_constant_discr_bound) (h₁ : dedekind_field_condition_94) (hb : period_point_number_field_extension_condition)
    (hgen : intermediate_field_condition_98) (hD : period_point_open_set_condition) (hT : galois_extension_condition_1)
    (hL : dedekind_extension_condition_8) (hP : number_field_integrality_condition_6) (hN : period_variable_not_mem_relation_ideal)
    (hH : arithmetic_lattice_condition_1) : lang_silverman_bound_by_bad_primes :=
  dedekind_matrix_criterion hθ h₁ hb hgen hD hT hL hP hN hH geometric_differential_criterion
    scheme_differential_property is_domain_complex_tensor_affine_sections scheme_field_condition_3
    scheme_morphism_of_scheme_conditions has_strict_fderiv_at_of_holomorphic_on_open scheme_matrix_field_criterion
    geometric_differential_continuity scheme_structure_theorem geometric_linear_independence
    scheme_differential_criterion number_field_intermediate_field_property number_field_base_change_1
    number_field_finite_family_1 dedekind_local_condition_holds height_one_prime_property_1
    dedekind_number_field_theorem dedekind_number_field_condition_28 integral_integer_condition_holds
    intermediate_field_scheme_criterion

theorem dedekind_field_of_matrix_condition (hθ : lang_silverman_constant_discr_bound) (h₁ : dedekind_field_condition_94) (hb : period_point_number_field_extension_condition)
    (hgen : intermediate_field_condition_98) (hD : period_point_open_set_condition) : lang_silverman_bound_by_bad_primes :=
  dedekind_condition_of_lang_silverman hθ h₁ hb hgen hD galois_extension_property matrix_differential_estimate_1
    period_relation_ideal_prime dedekind_matrix_field_property dedekind_matrix_field_criterion

end w_arith.AbelianHeights_1
