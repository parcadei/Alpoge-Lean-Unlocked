module

public import P.CurveConditionOfPrimeBound_M10421
public import P.NumberFieldHeightOneProperty_M37328
public import P.WeierstrassAbsoluteValueEstimate_M41374
public import P.WeierstrassMeromorphicity_M94959
public import P.PeriodLatticeCountable_M49247
public import P.PeriodLatticeCountable_M98172
public import P.NormAddCircleEq_M94160
public import P.WeierstrassAbsoluteEstimate_M56848
public import P.PeriodUniformizationOfSzpiroAndAuxilia_M71494
public import P.WeierstrassPrimeMeromorphicProperty_M23300
public import P.RemainderUniqueOfDvdSub_M05945
public import P.LogAbsNormNonneg_M66858
public import P.PeriodInvariantEqZeroOfMultipleRoot_M85501
public import P.MeromorphicWeierstrassIdentity_M31922
public import P.PrimeResidueArithmetic_M92877
public import P.MeromorphicProperty_M31228
public import P.EllipticGaloisBound_M82253
public import P.GaloisActionMul_M09967
public import P.FgAdjoinAndIsTranscendenceBasis_M91468
public import P.HalfPeriodCubicEqZero_M83996
public import P.OneLeOneAddLogDiscr_M98058
public import P.FiniteSubmoduleProperty_M97068
public import P.DiscriminantPowLeTorsionInvariantAbs_M76565
public import P.NumberFieldIntegrality_M86688
public import P.WeierstrassMeromorphic_M98477
public import P.MeromorphicWeierstrassIdentity_M33278
public import P.AbsFloorPrimePowerMulLe_M78607
public import P.WeierstrassMeromorphicConditionHolds_M56188
public import P.MeromorphicLinearIndependence_M32425
public import P.WeierstrassAlgebraicBound_M67608
public import P.EllipticAbsEstimate_M82045
public import P.LocalPointHeightNeg_M51331
public import P.WeierstrassAbsBound_M82741
public import P.WeierstrassRealBound_M42527
public import P.DedekindWeierstrassProperty_M19061
public import P.AbsMulEntryLe_M08786
public import P.LogAbsNormPos_M11957
public import P.WeierstrassPAndDerivLimitsAtZero_M95705
public import P.FinitePlaceOrderNatCastNonneg_M02837
public import P.HeightOnePrimeBound_M95895
public import P.OnePointOrderMul_M51567
public import P.WeierstrassAlgebraicCondition_M06228
public import P.ValuationLeOfDifferentialComparison_M69991
public import P.MeromorphicUniformizationConditionHold_M49869
public import P.WeierstrassReductionConditionHolds_M58345
public import P.WeierstrassPrimeProperty_M21724
public import P.TrivialAbsoluteValueNonarchimedean_M82802
public import P.WeierstrassFieldReduction_M98718
public import P.WeierstrassFiniteBound_M96011
public import P.WeierstrassPrimeBound_M40308
public import P.GloballyMinimalOfCoprime_M31109
public import P.EllipticFinitePlaceEstimate_M20248
public import P.IsAlgebraicOfFiniteStableSet_M47145
public import P.WeierstrassPrimeLatticeProperty_M64394
public import P.MemRangeOfIsAlgebraic_M95294
public import P.MeromorphicContinuationCondition_M68449
public import P.OppositeEigenvectorCriterion_M84976
public import P.SerreUniformityStatementHolds_M45854
public import P.WeierstrassMeromorphicity_M79526

@[expose] public section

namespace Corollaries_1

theorem serre_uniformity_holds : serre_uniformity_4 :=
  local_height_estimate_4 (dedekind_weierstrass_property weierstrass_absolute_value_estimate_2)
    (weierstrass_abs_bound weierstrass_absolute_value_estimate_2) (elliptic_abs_estimate weierstrass_absolute_value_estimate_2)

theorem weierstrass_absolute_value_bound : torsion_invariant_abs_value_dichotomy :=
  weierstrass_absolute_value_condition serre_uniformity_holds (weierstrass_real_bound prime_sum_bound_1)

theorem number_field_curve_bound : torsion_invariant_nonzero_and_local_residue :=
  elliptic_prime_estimate number_field_height_one_property_2 discriminant_pow_le_torsion_invariant_abs
    (weierstrass_absolute_estimate (weierstrass_finite_bound_2 serre_uniformity_statement_holds)
      weierstrass_absolute_value_bound discriminant_pow_le_torsion_invariant_abs)

theorem torsion_invariant_order_alternatives : serre_uniformity_question_3 :=
  weierstrass_algebraic_bound weierstrass_reduction_condition_holds_5 number_field_curve_bound

theorem weierstrass_condition_holds_1 : serre_uniformity_condition_1 := fun hf =>
  have ha := weierstrass_meromorphic_reduction hf weierstrass_meromorphicity_1 weierstrass_p_and_deriv_limits_at_zero
  weierstrass_meromorphic_identity hf (meromorphic_weierstrass_identity_1 hf (weierstrass_meromorphic_bound_holds hf))
    (weierstrass_meromorphic ha (weierstrass_meromorphicity weierstrass_meromorphicity_1 ha))

theorem serre_uniformity_bound_holds : serre_uniformity_bound := fun hf =>
  have hh := weierstrass_meromorphic_bound_holds hf
  have ho := meromorphic_curve_condition_1 hh weierstrass_meromorphicity_1
  meromorphic_weierstrass_identity finite_submodule_property
    (meromorphic_continuation_condition_2 meromorphic_property ho weierstrass_p_and_deriv_limits_at_zero finite_submodule_property)
    (weierstrass_arithmetic_reduction_holds hf hh weierstrass_meromorphicity_1 weierstrass_p_and_deriv_limits_at_zero
      meromorphic_property ho)

theorem weierstrass_bound_of_sharp_szpiro (hu : sharp_szpiro_conjecture_4) (hf : sharp_szpiro_conjecture_3)
    (hs : sharp_szpiro_conjecture) : j_denominator_radical_height_bound :=
  have hg := weierstrass_condition_holds_1 hf
  have hn := serre_uniformity_bound_holds hf
  have hb := period_uniformization_of_szpiro_and_auxiliaries hu (meromorphic_uniformization_condition_holds hg hn weierstrass_meromorphic_condition_holds_1)
    complex_period_estimate hs
  have hc := weierstrass_prime_meromorphic_property hb
    (weierstrass_meromorphic_independence hu hg hn meromorphic_linear_independence)
  have ht := weierstrass_prime_lattice_property weierstrass_reduction_condition_holds_5
    (weierstrass_integrality_property is_algebraic_of_finite_stable_set) prime_residue_arithmetic hc
  elliptic_finite_place_estimate dedekind_curve_hypothesis_holds number_field_integrality_26 ht
    invariant_line_or_contains_sl_of_dvd_card
    (curve_condition_of_prime_bound (weierstrass_field_reduction weierstrass_reduction_condition_holds_5 weierstrass_prime_property)
      number_field_curve_bound (weierstrass_algebraic_condition weierstrass_reduction_condition_holds_5 hb)
      (dedekind_curve_bound_3 dedekind_field_bound_holds))
    (curve_condition_of_height_one
      (elliptic_local_bound weierstrass_reduction_condition_holds_5 height_one_prime_bound_2 elliptic_galois_bound
        torsion_invariant_order_alternatives ht)
      (dedekind_weierstrass_estimate_3 dedekind_field_bound_holds))

theorem j_bound_of_sharp_szpiro (hu : sharp_szpiro_conjecture_4) (hf : sharp_szpiro_conjecture_3) (hs : sharp_szpiro_conjecture)
    (hj : szpiro_discriminant_condition) : serre_uniformity_7 := fun h =>
  local_weierstrass_criterion (weierstrass_bound_of_sharp_szpiro hu hf hs) weierstrass_arithmetic_bound_3 (hj h)

theorem dedekind_weierstrass_condition_11 : serre_uniformity_question :=
  modular_weierstrass_correspondence weierstrass_prime_bound_4

theorem curve_estimate_of_sharp_szpiro (hu : sharp_szpiro_conjecture_4) (hf : sharp_szpiro_conjecture_3)
    (hs : sharp_szpiro_conjecture) (hz : szpiro_growth_of_hypersurface_estimates) : uniform_galois_image := fun h =>
  dedekind_weierstrass_condition_11 (weierstrass_bound_of_sharp_szpiro hu hf hs) (hz h)

end Corollaries_1
