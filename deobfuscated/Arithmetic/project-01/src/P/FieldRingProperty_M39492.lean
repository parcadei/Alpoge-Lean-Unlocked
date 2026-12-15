module
public import P.ExistsLiftOfReduction_M59133
public import P.PolynomialAuxiliaryCondition_M77109
public import P.FiniteRingCriterion_M71145
public import P.SmoothChartAlgebraicity_M96693
public import P.ValuationPowApplyEq_M00647
public import P.AlgebraModuleCondition_M84854
public import P.ExistsChartDenominator_M01041
public import P.PolynomialCoordinateSpaceHolds_M16993
public import P.IdealFieldCondition_M55272
public import P.HomogeneousComponentSuccXMul_M88975
public import P.IsHomogeneousOfComponentMem_M99798
public import P.ChartRatioEqInvMul_M42282
public import P.PadicCoordinateEvalMap_M39145
public import P.ExistsPolynomialAevalTensor_M74489
public import P.InvMemLocalizationOfDvd_M05911
public import P.ParameterFiberChartCoe_M65959
public import P.PolynomialAlgebraCondition_M84061
public import P.DerivationVanishesOnBaseField_M43981
public import P.HomogeneousComponentMap_M18299
public import P.ExistsMultiplierMemLocalCutoff_M57550
public import P.ExistsMultiplierMemLocalCutoff_M75465
public import P.FiniteRingAlgebraCondition_M67788
public import P.FieldRingConditionHolds_M76754
public import P.PolynomialMethodConditionHolds_M93133
public import P.FiniteGroupIndexProperty_M93637
public import P.CoordinateFactorMulInv_M48458
public import P.MemResidueActionIff_M69036
public import P.UnitActionOfHomogeneous_M70467
public import P.LocalizationAwayOfKernel_M82077
public import P.SubalgebraOfLocalizationAway_M40348
public import P.PolynomialIdealResult_M11399
public import P.MemDenominatorIdealIff_M74230
public import P.CoordinateUnitRatioEqDiv_M83649
public import P.MemRatiosIffMemRange_M45112
public import P.CoordinateNormIsUnit_M21940
public import P.FiniteAlgebraPolynomialCondition_M98089
public import P.MemRatiosIffMemRange_M59013
public import P.FinitePolynomialRelation_M84667
public import P.CoordinateNormIsUnit_M96813
public import P.ThetaTransformationLaw_M02682
public import P.MatrixPolynomialCriterion_M24937
public import P.PolynomialSystemTheorem_M31095
public import P.MulMemAdditiveClosure_M56842
public import P.MatrixPolynomialCriterion_M27641
public import P.CutoffLeSpanRelationTerms_M36338

@[expose] public section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open valuation_level_condition

theorem field_ring_property_1 : polynomial_bound_condition_3 := polynomial_algebra_condition_4 field_ring_compatibility_3

theorem rational_field_ring_condition : polynomial_transfer_condition_2 :=
  multivariate_polynomial_identity_8 field_ring_condition_holds_1 field_ring_property_1 ideal_submodule_condition_1
    field_ring_condition_3 finite_field_submodule_condition linear_independence_submodule_condition_1 finite_ring_algebra_condition
    polynomial_tensor_quotient_identity

theorem finite_rational_field_condition : point_transfer_of_evaluation_ideal_degree :=
  finite_field_condition_of_polynomial_data algebra_module_condition field_localization_base_change polynomial_coordinate_space_holds
    (polynomial_ideal_condition_14 ideal_field_condition_4 number_field_polynomial_condition_143 polynomial_specialization_condition_74)
    homogeneous_coordinate_condition polynomial_system_bound_4 homogeneous_polynomial_lifting polynomial_relation_condition_53

theorem polynomial_fiber_condition_holds : polynomial_fiber_condition_2 :=
  finite_algebra_polynomial_condition_1 field_ring_condition_holds_2

theorem specialization_data_of_unit : exists_specialization_data_of_is_unit :=
  specialization_data_of_unit_1 field_ring_condition_holds_1 rational_field_ring_condition
    (field_polynomial_identity field_ring_condition_holds_1 field_ring_property_1) finite_rational_field_condition
    (ring_polynomial_identity polynomial_method_condition_holds finite_group_field_condition matrix_linear_independence_condition_1
      polynomial_auxiliary_condition_2)
    polynomial_ring_condition_3 (polynomial_evaluation_condition_20 polynomial_fiber_condition_holds)

theorem regular_reconstruction : w_arith.AbelianHeights_1.exists_regular_reconstruction :=
  specialization_of_polynomial_system_1 field_ring_condition_holds_1 specialization_data_of_unit
    (exists_compatible_root_translation_morphism field_ring_condition_holds_2 ring_algebra_criterion_2 polynomial_method_condition_holds)
    (submodule_polynomial_condition field_ring_condition_holds_2)
    (matrix_polynomial_criterion_1 field_ring_condition_holds_2) field_submodule_property
    (matrix_polynomial_criterion_3 polynomial_system_theorem ring_algebra_criterion_2)
    (matrix_polynomial_condition_holds polynomial_system_theorem) (polynomial_ideal_result field_ring_condition_holds_1)
    (polynomial_ideal_property_2 (polynomial_ideal_result field_ring_condition_holds_1))
    (submodule_polynomial_criterion field_ring_condition_holds_2)
    (finite_polynomial_relation polynomial_fiber_condition_holds polynomial_coordinate_space_holds)
    (polynomial_condition_of_divisor_spaces multivariate_relation_condition_holds local_divisor_spaces_2 polynomial_method_condition_holds) polynomial_system_theorem

theorem projective_chart_of_presentation : rational_field_condition_3 := rational_polynomial_field_condition curve_open_pair_data.polynomial_identity_property

theorem exists_localized_reduction_model (k : Type) [Field k] :
    ∃ (F : ProjectiveChartData ℤ (RatFunc ℚ) 0) (ρ : F.ResidueFieldSpecialization k),
      Nonempty (LocalizedReductionModel ρ 1 (FractionRing ρ.Red)) := by
  obtain ⟨F, i, E, h, hρ⟩ := projective_chart_of_presentation
  obtain ⟨ρ⟩ := hρ k
  exact ⟨F, ρ, specialization_data_of_unit _ _ _ F k ρ i E 1 _ (AlgHom.id _ _) Function.injective_id
    (h ▸ dvd_rfl) (by simp)⟩

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
