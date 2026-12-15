import P.MonicSpecializationBound_M28037
import P.LogarithmicFormValuation_M50855
import P.EvalBinaryDehomogenization_M24246
import P.ModelLiftingPrinciples_M53354
import P.PrimeSpecializationOfUniformizer_M87944
import P.ModularBasisConditionHolds_M08437
import P.DetRestrictScalarsComplex_M94226
import P.PrimeSpecializationOfUniformizer_M34374
import P.FiniteSetMeasureHolds_M91530
import P.BijectiveProdOfBasisLifts_M40834
import P.ExistsAuxiliaryOfOrbitApproximation_M06653
import P.LiftDifferentialSumEq_M53598
import P.ValueDirectSumGeLogCard_M18078
import P.PresentationSupportRestriction_M95090
import P.MatrixContinuityOfValuation_M46613
import P.PrimeSpecializationOfUniformizer_M15491
import P.EllipticRelationDescent_M46593
import P.RingOperationFiltration_M09997
import P.UniformizerMem_M25999
import P.HomogeneousMonomialCircuit_M52338
import P.BoundedGeneratedFamilyTransfer_M12161
import P.ResidueDerivationData_M34723
import P.TwoSidedPhaseProductIdentity_M65969
import P.PolynomialSystemOfJacobianNeZero_M75140
import P.AevalSmulOfHomogeneous_M10687
import P.ExistsHomogeneousSubstitution_M48025
import P.TangentMinorCrossIdentity_M56673
import P.DerivationMvPolynomialAeval_M58305
import P.NaturalFieldDifferentiation_M92714
import P.ResidueCongrMul_M02160
import P.ResidueCongrMul_M37532
import P.HasValueAtUnique_M01205
import P.NatFieldOfFinset_M30863
import P.PrimeSpecializationOfUniformizer_M53839
import P.AbsValueValuationCompatibility_M66176
import P.PrimeSpecializationOfUniformizer_M05489
import P.ExistsCountableCompatibleExtension_M45404
import P.NaturalFieldAlgebraCriterion_M38671
import P.PointSubgroupOfValuationConditions_M68649
import P.NormalizedAevalMemChart_M99599
import P.WedgeSmulEval_M80061
import P.CoordMemLocalRing_M91297

open w_arith.V.SchemeSetting_1 w_arith.ValuedFieldExtensions_1

namespace w_arith.uniform_bombieri_lang

theorem stable_lift_resolution_of_section_frames : SmoothCenterResolutionWithNormalizedGap where
  monomial := valuation_ideal_criterion_5
  equations := arithmetic_system_holds
  differentials := ValuedFieldExtensions_1.stable_lift_resolution_of_section_frames.differentials
  parameters := parameter_size_condition_holds
  trdeg := finite_field_algebra_condition
  centre := valuation_tuple_compatible
  discrete := centered_valuation_holds
  mem_range_of_mem_all_dvr := valuation_integral_of_reduction geometric_absolute_value_condition ValuedFieldExtensions_1.stable_lift_resolution_of_section_frames.prime_ideal_condition_3 bombieri_bound_condition_holds
  dependent := valued_integral_polynomial_property
  chart_quotient_relations := field_ring_of_polynomials
  prime_valuation_condition_13 := differential_regular_of_subset
  valued_field_algebra_criterion := valued_field_algebra_criterion
  number_field_valuation_condition_holds_7 := number_field_valuation_condition_holds_7
  valuation_condition_of_model_lifting_1 := valuation_condition_of_model_lifting_1

theorem model_lifting_principles_1 : ModelLiftingPrinciples where
  continuous_integrable := continuous_integrability
  parts := modular_basis_condition_holds
  change := integral_symplectic_affine_map_exists
  d_skew_adjoint := nat_field_condition_1
  partition := finite_set_measure_holds
  implicit := differentiability_holds_1
  matrix_submodule_structure := polynomial_constraint_of_analytic_bounds
  dual := subfield_valuation_of_linear_independence
  field_parameter_condition_2 := finite_matrix_field_property
  field_algebra_condition_12 := finite_matrix_algebra
  transport := matrix_continuity_of_valuation
  extend := bombieri_lang_height_of_local
  embed := adjoin_property
  complexify_polynomial := valuation_condition_of_reduction_atlas
  natural_field_condition_2 := valuation_derivation_field_criterion
  split := adjoint_spectral_condition_of_local
  residueField := intermediate_field_valuation_statement
  residue := arithmetic_polynomial_integral_matrix_witness_1
  bounded := bounded_of_reduction_and_atlas
  dual_integrality_2 := scheme_criterion_2
  scale := rational_ultrascale
  multivariate_polynomial_condition_48 := mv_polynomial_specialization
  stable_lift_of_double_jump := tangent_minor_extension_condition
  differential_expression := nat_field_of_continuous_polynomial
  transition := natural_field_differentiation
  field_index_condition := prime_set_field_property
  overlap := finite_field_index_property
  field_index_condition_1 := projective_field_criterion
  finite_place_valuation_condition_1 := nat_field_of_finset
  root := local_period_chart_of_reduction
  abs_value_valuation_data := abs_value_valuation_compatibility_1
  wedge := nat_field_condition
  decompose := measure_integral_identity
  valuation_ideal_condition_holds := natural_field_algebra_criterion
  valuation_condition_of_geometric_reduction := point_subgroup_of_valuation_conditions_1
  field_valuation_condition_8 := polynomial_field_valuation
  ideal_valuation_condition_holds := natural_field_condition_1
  number_field_algebra_bound := field_growth_condition_holds

theorem finite_place_valuation_condition_1 : ideal_valuation_condition_5 := (dyadic_derivation_of_model_lifting stable_lift_resolution_of_section_frames model_lifting_principles_1).1

theorem valuation_ideal_condition_holds : valuation_ideal_condition := (dyadic_derivation_of_model_lifting stable_lift_resolution_of_section_frames model_lifting_principles_1).2.1

theorem valuation_condition_of_geometric_reduction : PointSubgroupData := (dyadic_derivation_of_model_lifting stable_lift_resolution_of_section_frames model_lifting_principles_1).2.2.1

theorem ideal_valuation_condition_holds : ideal_valuation_condition := (dyadic_derivation_of_model_lifting stable_lift_resolution_of_section_frames model_lifting_principles_1).2.2.2.1

theorem number_field_algebra_bound : ideal_valuation_bound := (dyadic_derivation_of_model_lifting stable_lift_resolution_of_section_frames model_lifting_principles_1).2.2.2.2

theorem finite_place_ideal_bound (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K)
    (Δ : GradedEquationFamily X) (n : ℕ) (hΔ : indexed_number_field_valuation_condition Δ n) (F : Type) [Field F] [NumberField F] [Algebra F L]
    (S : Finset (NumberField.FinitePlace F)) (h : IsDense X {y | finite_place_coordinate_condition_2 Δ S y}) :
    ¬ ∃ (p m : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : _), graded_differential_condition Δ n m ω f :=
  have := (algebraMap L ℂ).charZero
  (ideal_valuation_condition_holds L K X Δ n hΔ).1 ((number_field_valuation_extension_property L K X Δ n hΔ).1 F S h)

end w_arith.uniform_bombieri_lang
