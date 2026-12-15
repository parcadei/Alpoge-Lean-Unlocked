module
public import P.ComputableIgnoreThirdArgument_M75827
public import P.MvPolynomialConditionOfConstantBound_M03587
public import P.FiniteValuationLtOne_M65205
public import P.NumberFieldProperty_M50508
public import P.HeightRatCast_M88170
public import P.RootHeightLeLogCoeffSum_M18912
public import P.NumberFieldValuationConditionHolds_M23514
public import P.HeightSumLeSumHeightAddLogTwo_M00166
public import P.CoeffHeightMulVariableLe_M35419
public import P.SupportCardLeOfTotalDegree_M70097
public import P.PolynomialOfCoefficientsEq_M92183
public import P.PolynomialIndexOne_M70977
public import P.ExponentialLeFivefoldIterate_M97811
public import P.ExpNatLeThreePow_M46988
public import P.AbsCoeffMulLe_M43850
public import P.NatDegreeAuxiliaryCoeffLe_M57926
public import P.AbsoluteValueExtensionEstimate_M62366
public import P.CoeffPolynomialTransform_M17631
public import P.NumberFieldBound_M90246
public import P.FinitePolesOrRootCongruences_M84627
public import P.ComputableSumRange_M89847
public import P.ComputableParametricIterate_M99265
public import P.MapAuxPolynomialRat_M16405
public import P.SumLogBlockBoundsLe_M83936
public import P.ArchimedeanWeightNonneg_M92478
public import P.PrimitiveTaylor_M10137
public import P.QuadraticSequenceIdentity_M94862
public import P.PolynomialExtensionCondition_M89251
public import P.PrimeConditionMulMul_M55851
public import P.PolynomialBoundOfMonotone_M26102
public import P.NatDegreeSpecializationLeTotalDegree_M42539
public import P.PolynomialIndexOne_M44655
public import P.NumberFieldLiftCondition_M73432
public import P.BoundOfDisjointPrimeSupports_M67281
public import P.PairHeightNonneg_M87095
public import P.RoundedIndexBoundOfNotMem_M90244
public import P.NatDegreeSpecializeEq_M52413
public import P.ExistsLevelOfAuxiliaryRoot_M44893
public import P.EvalPairDeterminantPolynomial_M78678
public import P.NumberFieldPolynomialEstimate_M41003
public import P.PolynomialFieldCondition_M97118
public import P.GenusConditionVariable_M09164
public import P.ExponentLeSumExponentOfInjective_M73128
public import P.ValuationEvalLeOneOfCoeffLeOne_M39613
public import P.NumberFieldLiftEstimate_M39796
public import P.PackingBoundLePowTwo_M70247
public import P.PackingBoundLePowTwo_M12308
public import P.EqLinearPowOfUniqueRoot_M75253
public import P.PowMulSuccLeExpCube_M02353
public import P.RationalPairDegreeEqTwo_M15103
public import P.DistSqEqSymmIntegral_M35915
public import P.ComplexSetConditionNormalize_M46791
public import P.ComplexRationalFieldCondition_M93983
public import P.FiniteLogEstimate_M84487
public import P.FiniteValuationLtOne_M95423
public import P.MvPolynomialHeightCondition_M95140
public import P.LiftGeShiftedBound_M13057
public import P.PolynomialOfCoefficientsEq_M48463
public import P.AdjointOrbitApproximationBound_M83042
public import P.RootHeightLe_M79927
public import P.QuadraticAdjoinRootRepresentation_M83778
public import P.ComplexDistSqEqConjugateProduct_M52997
public import P.ExistsGeneralizedCircle_M21052
public import P.PowMulSuccLeExpCube_M97480
public import P.DistComplexAffine_M66583
public import P.BoundedConfigurationRestrict_M80904
public import P.DistanceConditionIsometryIff_M48043
public import P.BoundedTupleOfImage_M37855
public import P.ExistsFiniteGeneratorsAffineImage_M45641
public import P.ExistsVanishingBivariatePolynomial_M03246
public import P.ExistsSubballAvoidingFiniteSet_M66264
public import P.FiniteValuationLtOne_M95858
public import P.ExceptionalMono_M51925
public import P.ExceptionalMono_M37568
public import P.ExceptionalMono_M33272
public import P.RationalOfLinearSystem_M39046
public import P.ExistsBoundedPolynomialParameter_M51237
public import P.RatCastMemOfParameter_M99830
public import P.SubsetLineOrExistsParameter_M74075
public import P.NatAbsCoeffLeOfUnitTorusBound_M98816
public import P.PrimePowerWindowAuxBounds_M35654
public import P.FiniteValuationNeOne_M89917
public import P.DistEqRationalParameter_M09932

public section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField w_arith.V.EffectiveForm_1

private theorem sequence_bound_of_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) : sequence_bound_condition G 2 polynomial_arithmetic_growth_conditions :=
  number_field_bound_of_dedekind_lift root_height_le_log_coeff_sum number_field_matrix_estimate_3 number_field_polynomial_bound_86
    polynomial_dedekind_condition number_field_polynomial_condition_113 polynomial_number_field_estimate
    dedekind_field_criterion_5 dedekind_lift_criterion continuous_derivative_exists number_field_polynomial_assertion hG

section node_set_condition

variable {C : ℕ → ℕ → ℕ → ℕ → ℕ}

private theorem diagonal_bound_spec (hC : polynomial_bound_spec_4 C) :
    (field_polynomial_bound_condition_2 (diagonal_bound_1 C) ∧ uniform_integer_condition (diagonal_bound_1 C 2)) ∧
      diagonal_bound_condition (diagonal_bound_1 C) ∧
        auxiliary_polynomial_bound_condition (diagonal_bound_1 C) ∧ fixed_number_field_bound (diagonal_bound_1 C 3) :=
  diagonal_bounds_of_integer_estimate number_field_aux_polynomial_spec number_field_polynomial_property_41 intermediate_field_polynomial_condition_58 number_field_polynomial_estimate_43
    integral_polynomial_field_condition_1 polynomial_extension_condition_40 number_field_polynomial_criterion_7 hC

theorem diagonal_bound_two_spec (hC : polynomial_bound_spec_4 C) : uniform_integer_condition (diagonal_bound_1 C 2) := (diagonal_bound_spec hC).1.2

theorem diagonal_integer_bound (hC : polynomial_bound_spec_4 C) : field_polynomial_bound_condition_2 (diagonal_bound_1 C) := (diagonal_bound_spec hC).1.1

theorem diagonal_polynomial_bound (hC : polynomial_bound_spec_4 C) : diagonal_bound_condition (diagonal_bound_1 C) :=
  (diagonal_bound_spec hC).2.1

theorem polynomial_estimate_of_diagonal_bound (hC : polynomial_bound_spec_4 C) : auxiliary_polynomial_bound_condition (diagonal_bound_1 C) := (diagonal_bound_spec hC).2.2.1

theorem scaled_diagonal_bound (hC : polynomial_bound_spec_4 C) :
    nonsquare_polynomial_test_bound fun r => (r + 1) * (diagonal_bound_1 C r + 1) :=
  polynomial_bound_of_monotone ((specialized_bound_prime_power_window C).1.iterate _) (polynomial_estimate_of_diagonal_bound hC)

theorem diagonal_bound_three_spec (hC : polynomial_bound_spec_4 C) : fixed_number_field_bound (diagonal_bound_1 C 3) :=
  (diagonal_bound_spec hC).2.2.2

end node_set_condition

private theorem number_field_growth_certificate {A : ℕ → ℕ → ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {g : ℕ}
    (hF : Module.finrank ℚ F ≤ g) (hL : field_solution_bound F (unimodular_lift_bound_2 (jump_1 (jump_1 (specialize_arithmetic_bound A))) 2) g) :
    number_field_parameter_condition_3 F g (specialized_growth_bound A g) ∧ eventual_projective_orbit_place_condition F g (specialized_growth_bound A g) :=
  have hT := sequence_bound_of_prime_power_window (specialized_bound_prime_power_window A).jump_1.jump_1
  arithmetic_bound_of_polynomial_conditions_1 number_field_property_11 root_height_le_log_coeff_sum number_field_bound_8
    height_one_prime_condition_1 (number_field_integral_map_criterion natural_finset_condition)
    (binary_polynomial_number_field_condition number_field_map_condition) number_field_polynomial_estimate_14
    number_field_lift_estimate number_field_bound_19 number_field_map_condition_1 hT
    (number_field_bound_of_ideal_conditions number_field_valuation_condition_holds_23 number_field_polynomial_bound_115 number_field_polynomial_assertion
      multivariate_specialization_condition_3 dedekind_form_condition number_field_lift_condition finite_number_field_condition
      polynomial_field_condition_3 dedekind_genus_condition dedekind_iteration_condition dedekind_field_estimate_3
      (specialized_bound_prime_power_window A) hT) hF hL

theorem field_bound_of_integer_bound {F : Type} [Field F] [NumberField F] {C : ℕ → ℕ → ℕ → ℕ}
    (h : separable_int_polynomial_estimate_condition F C) : number_field_parameter_bound_spec F (specialized_growth_bound fun e H _ n => C e H n) :=
  fun g hF => (number_field_growth_certificate hF (integral_bound_of_specialized_bound h (lift_bound_le_double_jump _ 2) g)).1

theorem field_condition_of_constant_family {F : Type} [Field F] [NumberField F] {C : ℕ → ℕ → ℕ → ℕ}
    (h : separable_int_polynomial_estimate_condition F C) : number_field_bound_spec_2 F (specialized_growth_bound fun e H _ n => C e H n) :=
  fun g hF => (number_field_growth_certificate hF (integral_bound_of_specialized_bound h (lift_bound_le_double_jump _ 2) g)).2

theorem number_field_bound_of_polynomial {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : polynomial_bound_spec_2 A) :
    uniform_field_parameter_and_growth_bound (specialized_growth_bound A) :=
  fun _ _ _ _ hF => number_field_growth_certificate hF.1 (integral_bound_of_field_condition h (lift_bound_le_double_jump A 2) hF)

theorem prime_bound_of_rational_estimate {C : ℕ → ℕ → ℕ → ℕ} (h : separable_int_polynomial_estimate_condition ℚ C) :
    eventual_primitive_prime_divisor_bound (specialized_growth_bound fun e H _ n => C e H n) :=
  dedekind_dynamics_condition _ rat_cast_height_parameter_bounds (field_bound_of_integer_bound h)

theorem field_bound_of_polynomial_bound {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : polynomial_bound_spec_2 A) (F : Type)
    [Field F] [NumberField F] :
    number_field_parameter_bound_spec F
      (specialized_growth_bound fun e H _ n => A e H (Module.finrank ℚ F) n * (1 + (discr F).natAbs)) :=
  field_bound_of_integer_bound (polynomial_bound_number_field h F)

theorem field_estimate_of_polynomial_bound {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : polynomial_bound_spec_2 A)
    (F : Type) [Field F] [NumberField F] :
    number_field_bound_spec_2 F
      (specialized_growth_bound fun e H _ n => A e H (Module.finrank ℚ F) n * (1 + (discr F).natAbs)) :=
  field_condition_of_constant_family (polynomial_bound_number_field h F)

theorem prime_bound_of_polynomial_bound {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : polynomial_bound_spec_2 A) :
    eventual_primitive_prime_divisor_bound (specialized_growth_bound fun e H _ n => A e H 1 n) :=
  prime_bound_of_rational_estimate (polynomial_bound_rat h)

private theorem exists_admissible_growth_function {G : ℕ → ℕ} (hG : Num_100 G) (hR : extension_growth_bound_2 (unimodular_lift_bound_2 G 0)) :
    sequence_bound_condition G 4 fun G' => complex_set_line_count_condition G' ∧ complex_circle_counting_spec G' :=
  unimodular_bound_of_prime_power_window rat_cast_height_parameter_bounds root_height_le_log_coeff_sum polynomial_field_condition_holds_2
    dedekind_polynomial_estimate_1 complex_field_condition_1 complex_rational_distance_condition
    complex_rational_field_condition hG hR

private theorem sequence_bound_of_arithmetic_bound_1 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : polynomial_bound_spec_2 A) {G : ℕ → ℕ} (hG : Num_100 G)
    (hA : ∀ b, specialize_arithmetic_bound A b ≤ G b) : sequence_bound_condition G 8 uniform_arithmetic_growth :=
  number_field_bound_of_multivariate_data number_field_property_11 rat_cast_height_parameter_bounds root_height_le_log_coeff_sum
    number_field_valuation_condition_holds_23 number_field_matrix_estimate_3 number_field_polynomial_bound_86 number_field_polynomial_bound_115
    number_field_bound_8 dedekind_field_condition_49 finite_log_estimate_4 dedekind_number_field_property_8
    mv_polynomial_height_condition dedekind_field_estimate number_field_polynomial_condition_150
    homogenized_height_condition number_field_polynomial_condition_200 intermediate_field_dedekind_condition
    number_field_log_estimate_11 complex_ring_condition complex_number_field_condition
    dedekind_lift_estimate hG (sequence_bound_of_prime_power_window hG) fun _ _ _ _ hF =>
      integral_bound_of_field_condition h (fun b => (hA b).trans (le_unimodular_lift_bound hG 2 b)) hF

theorem diagonal_growth_metric_estimates {K : ℕ → ℕ → ℕ → ℕ} (h : uniform_polynomial_bound_condition_2 K) :
    planar_set_line_count_condition (diagonal_growth_bound_3 fun e H _ n => K e H n) ∧
      polynomial_height_bound_condition (diagonal_growth_bound_3 fun e H _ n => K e H n) := by
  have hG := specialized_bound_prime_power_window fun e H _ n => K e H n
  have h₁ := exists_admissible_growth_function hG (uniform_bound_of_diagonal_bound h fun g e he =>
    (neg_le_specialized_bound (fun e H _ n => K e H n) he le_rfl le_rfl le_rfl).trans (le_unimodular_lift_bound hG 0 g))
    12 (by norm_num)
  exact ⟨(dedekind_field_estimate_10 _).1 h₁.1, (dedekind_field_estimate_10 _).2 h₁.2⟩

theorem diagonal_growth_bound_spec {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : polynomial_bound_spec_2 A) :
    planar_counting_bound (diagonal_growth_bound_3 A) :=
  (complex_metric_bound _).1
    (sequence_bound_of_arithmetic_bound_1 h (specialized_bound_prime_power_window A) (fun _ => le_rfl) 12 (by norm_num))

theorem diagonal_growth_bound_of_polynomial_bound {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : polynomial_bound_spec_2 A) :
    planar_set_line_count_condition (diagonal_growth_bound_3 fun e H _ n => 3 ^ A e H 1 n) ∧
      polynomial_height_bound_condition (diagonal_growth_bound_3 fun e H _ n => 3 ^ A e H 1 n) :=
  diagonal_growth_metric_estimates (integer_bound_of_polynomial_bound h)

theorem diagonal_sum_polynomial_estimates {A : ℕ → ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ → ℕ → ℕ} (hA : polynomial_bound_spec_2 A)
    (hK : uniform_polynomial_bound_condition_2 K) :
    uniform_coefficient_bound_1 (diagonal_growth_bound_3 fun e H d n => A e H d n + K e H n) ∧
      polynomial_bound_condition_5 (diagonal_growth_bound_3 fun e H d n => A e H d n + K e H n) ∧
      diagonal_growth_bound_condition (diagonal_growth_bound_3 fun e H d n => A e H d n + K e H n) ∧
      polynomial_height_bound_condition_2 (diagonal_growth_bound_3 fun e H d n => A e H d n + K e H n) := by
  have hG := specialized_bound_prime_power_window fun e H d n => A e H d n + K e H n
  refine dedekind_bound_of_prime_power_window complex_field_condition_1 finite_set_number_field_condition
    complex_metric_bound rational_dedekind_condition dedekind_conic_condition
    dedekind_number_field_criterion_1 hG (exists_admissible_growth_function hG (uniform_bound_of_diagonal_bound hK fun g e he => ?_))
    (sequence_bound_of_arithmetic_bound_1 hA hG fun b => ?_)
  · exact ((Nat.le_add_left _ _).trans (neg_le_specialized_bound (fun e H d n => A e H d n + K e H n) he
      le_rfl le_rfl le_rfl)).trans (le_unimodular_lift_bound hG 0 g)
  · unfold specialize_arithmetic_bound
    gcongr
    exact Nat.le_add_right _ _

theorem diagonal_sum_finite_bound {A : ℕ → ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ → ℕ → ℕ} (hA : polynomial_bound_spec_2 A)
    (hK : uniform_polynomial_bound_condition_2 K) :
    polynomial_reduction_bound_condition (diagonal_growth_bound_3 fun e H d n => A e H d n + K e H n) := by
  have hG := specialized_bound_prime_power_window fun e H d n => A e H d n + K e H n
  have hF := exists_admissible_growth_function hG (uniform_bound_of_diagonal_bound hK fun g e he =>
    ((Nat.le_add_left _ _).trans (neg_le_specialized_bound (fun e H d n => A e H d n + K e H n) he
      le_rfl le_rfl le_rfl)).trans (le_unimodular_lift_bound hG 0 g))
  have hC := sequence_bound_of_arithmetic_bound_1 hA hG fun b => by
    unfold specialize_arithmetic_bound
    gcongr
    exact Nat.le_add_right _ _
  have h₈ := hF 8 (by norm_num)
  exact (sequence_bound_condition.con_101 hG 8 fun _ l => complex_distance_arithmetic_criterion _
    (dedekind_field_criterion_3 _ _ l
      (complex_field_condition_1 _ _ (lift_of_lt_prime_power_window hG (by norm_num : 7 < 8))) h₈.1 h₈.2
      (hC 8 le_rfl))) 12 (by norm_num)

theorem diagonal_growth_estimate_of_polynomial_bound {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hA : polynomial_bound_spec_2 A) :
    uniform_coefficient_bound_1 (diagonal_growth_bound_3 fun e H d n => A e H d n + 3 ^ A e H 1 n) ∧
      polynomial_bound_condition_5 (diagonal_growth_bound_3 fun e H d n => A e H d n + 3 ^ A e H 1 n) ∧
      diagonal_growth_bound_condition (diagonal_growth_bound_3 fun e H d n => A e H d n + 3 ^ A e H 1 n) ∧
      polynomial_height_bound_condition_2 (diagonal_growth_bound_3 fun e H d n => A e H d n + 3 ^ A e H 1 n) :=
  diagonal_sum_polynomial_estimates hA (integer_bound_of_polynomial_bound hA)

theorem diagonal_growth_condition_of_polynomial_bound {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hA : polynomial_bound_spec_2 A) :
    polynomial_reduction_bound_condition (diagonal_growth_bound_3 fun e H d n => A e H d n + 3 ^ A e H 1 n) :=
  diagonal_sum_finite_bound hA (integer_bound_of_polynomial_bound hA)

theorem diagonal_growth_bound_of_mvpoly_bounds {B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : multivariate_bounds_spec B C) :
    polynomial_complexity_bound_condition (diagonal_growth_bound_3 fun e _ d _ => B e + C e d) ∧
      uniform_planar_bound (diagonal_growth_bound_3 fun e _ d _ => B e + C e d) ∧
      bounded_elimination_condition (diagonal_growth_bound_3 (fun e _ d _ => B e + C e d) 1) :=
  have h₁ := combine_number_field_conditions rat_cast_height_parameter_bounds number_field_valuation_condition_holds_23
    dedekind_field_criterion_5 number_field_polynomial_assertion dedekind_binary_form_condition finite_log_estimate_4
    number_field_polynomial_family_bound number_field_finset_condition_5 ded_101
    number_field_finite_family_condition number_field_binary_form_bound number_field_finite_family_estimate h
  ⟨h₁, exceptional_point_family_bound _ h₁⟩

theorem computable_growth_bounds {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable (diagonal_bound_1 A) ∧ Computable (specialized_growth_bound A) ∧ Computable (diagonal_growth_bound_3 A) :=
  have hE := finite_set_computability_2 A hA
  have hI := partial_recursive_condition_1
  ⟨(hI _ hE).1 5, (hI _ (hI _ (hI _ hE).2).2).1 9, (hI _ hE).1 12⟩

end Corollaries_1.NumberFieldPolynomials_4
