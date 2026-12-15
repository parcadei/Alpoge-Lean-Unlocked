module
public import P.NaturalBoundOfWeightedEstimates_M60932
public import P.FiniteCoordinateTheorem_M47472
public import P.IntegerVectorWeightNonneg_M31315
public import P.DetEqSchurComplementOfOne_M30341
public import P.FiniteSetTheorem_M19188
public import P.Core_M64539
public import P.LatticeRelationOfFieldTower_M91529
public import P.FamilySizeOfMemBox_M11067
public import P.FiniteBoundOfTower_M40029
public import P.IntegerBoxDifferenceBound_M32464
public import P.NormShiftedThetaTermLe_M25610
public import P.PowLeSpanBoundedMonomials_M66116
public import P.NormFourierSumSqLe_M11077
public import P.ProductCircleMeasureEstimate_M92934
public import P.FourDimensionalMomentBound_M00211
public import P.AbsCoordLeSqrtOfSizeLe_M63705
public import P.IndexCardinalityEstimate_M93756
public import P.RestrictionEstimateOfLocalBounds_M01098
public import P.DedekindBoundTheorem_M92759
public import P.AbsCoordLeAbsMaxCoord_M58882
public import P.WeightMulPrimitiveEntry_M68959
public import P.FiniteSetIndexBound_M84708
public import P.TotalDegreeAevalLeOfWeightedHomogeneou_M10842
public import P.FinitePrimeCriterion_M29149
public import P.PolynomialIndexEstimate_M37782
public import P.RowDependenceOrExistsInvertibleMinor_M83794
public import P.SquareDegreeAndLeadingCoeff_M50283
public import P.RenameInitialPolynomial_M34251
public import P.LeOneOfAddOneLeTwo_M22507
public import P.NumVarsLeMaximalHeight_M23158
public import P.SubstituteRenameCastAdd_M10766
public import P.BoundedOfVariableOrConstant_M32348
public import P.PowLeWindowIterate_M62827
public import P.MultivariatePolynomialEstimate_M64731
public import P.EvaluateDyadicConstant_M26963
public import P.DyadicBoundsNatAbs_M88308
public import P.EventualGaloisOfTranscendenceBasis_M93303
public import P.ContinuousTorusExpSum_M96312
public import P.FourierNegFrequency_M00339
public import P.FinsetBound_M85211
public import P.NatLogLeRealLogDiv_M25149
public import P.OneDivCeilReciprocalSuccLe_M55311
public import P.ContinuousTorusExpSum_M06804
public import P.MajorantIterateMono_M75600
public import P.ExistsEmbeddingTensorRetraction_M75571
public import P.ExistsDerivationTestFamily_M43845
public import P.DedekindBoundTheorem_M71618
public import P.SpecializationOfExpansion_M38379
public import P.FractionalPowerComparison_M02630
public import P.FractionalPowerComparison_M44807
public import P.CurveBoundOfMinpolyCriterion_M86542

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.ResidueIdeals
open w_arith.PolynomialMeasure_10.admissible_support_index w_arith.PolynomialMeasure_10.dedekind_domain_field_condition_2 w_arith.PolynomialMeasure_10.FiniteIndexSet

theorem rescaled_constant_estimate (C : ℝ → ℝ) (hP : real_bound_condition_1 C) :
    real_function_bound_condition fun ε => 3 + 3 * C ε * 4 ^ ε :=
  transformed_constant_estimate finite_set_theorem (point_system_of_tower det_eq_schur_complement_of_one finite_set_theorem) cases (weighted_quadruple_bound_of_finite_index det_eq_schur_complement_of_one finite_coordinate_theorem finite_index_theorem)
    (finite_bound_of_tower det_eq_schur_complement_of_one finite_coordinate_theorem finite_index_theorem finite_set_theorem) (quartic_bound_of_tower det_eq_schur_complement_of_one finite_coordinate_theorem finite_index_theorem) C hP

theorem transformed_real_bound (C : ℝ → ℝ) (hP : real_bound_condition_1 C) :
    measure_estimate_condition_1 fun ε => 3 + 3 * C ε * 4 ^ ε :=
  torus_measure_of_fourier_bounds torus_fourier_identity fourth_moment_count_estimate torus_fourier_condition_2 _ (product_circle_measure_estimate _ (rescaled_constant_estimate C hP))
    (rescaled_constant_estimate C hP)

theorem transformed_natural_bound (K : ℕ → ℕ) (hK : finite_coordinate_bound_2 K) :
    finite_index_bound fun n => ⌈3 + 3 * (K ⌈1 / (1 / ((n : ℝ) + 1))⌉₊ : ℝ) * 4 ^ (1 / ((n : ℝ) + 1))⌉₊ :=
  index_cardinality_estimate _ (rescaled_constant_estimate _ (finite_index_estimate_3 K hK))

theorem subspace_bound_of_lift (G G' : ℕ → ℕ) (lift : w_arith.V.EffectiveForm_1.Lift G G') (fibre : Corollaries_1.DifferentialMatrixModel.linear_ideal_degree_growth_condition G)
    (has_100 : w_arith.PolynomialMeasure_10.CoreHypotheses.nat_sequence_growth_condition G) : w_arith.PolynomialMeasure_10.subspace_bound_condition.integer_triple_cardinality_bound G' :=
  w_arith.PolynomialMeasure_10.subspace_bound_condition.restriction_estimate_of_local_bounds w_arith.PolynomialMeasure_10.Pair.dedekind_bound_theorem w_arith.PolynomialMeasure_10.subspace_bound_condition.finite_index_comparison
    w_arith.PolynomialMeasure_10.subspace_bound_condition.finite_set_coordinate_bound_1 w_arith.PolynomialMeasure_10.subspace_bound_condition.finite_set_index_bound
    (w_arith.PolynomialMeasure_10.CoreHypotheses.polynomial_krull_dimension_bound_1 w_arith.PolynomialMeasure_10.Fra_100.finite_prime_criterion_4) w_arith.PolynomialMeasure_10.subspace_bound_condition.polynomial_index_estimate
    w_arith.PolynomialMeasure_10.subspace_bound_condition.local_log_estimate w_arith.PolynomialMeasure_10.subspace_bound_condition.polynomial_conversion
    (w_arith.PolynomialMeasure_10.subspace_bound_condition.quotient_dimension_of_graph w_arith.PolynomialMeasure_10.CoreHypotheses.polynomial_ideal_bound w_arith.PolynomialMeasure_10.CoreHypotheses.mv_polynomial_dimension_estimate
      w_arith.PolynomialMeasure_10.CoreHypotheses.polynomial_krull_dimension_condition_1)
    w_arith.PolynomialMeasure_10.subspace_bound_condition.polynomial_restriction w_arith.PolynomialMeasure_10.subspace_bound_condition.polynomial_exponential_bound w_arith.PolynomialMeasure_10.subspace_bound_condition.multivariate_polynomial_estimate_15 G G' lift fibre has_100

theorem prime_average_bound_transfer (K G' : ℕ → ℕ) (hP : w_arith.PolynomialMeasure_10.PrimeAverages_1.prime_set_card_bound K)
    (lift : w_arith.V.EffectiveForm_1.Lift (fun n => 8 * w_arith.PolynomialMeasure_10.iteration_bound n * K (2 * n + 1)) G') :
    w_arith.PolynomialMeasure_10.PrimeAverages_1.growth_function_condition_4 G' :=
  w_arith.PolynomialMeasure_10.PrimeAverages_1.finite_measure_of_fourier_moment
    (w_arith.PolynomialMeasure_10.PrimeAverages_1.torus_measure_power_of_cardinality w_arith.PolynomialMeasure_10.PrimeAverages_1.fourier_measure_estimate w_arith.PolynomialMeasure_10.PrimeAverages_1.sum_of_scaled_parameter_values
      w_arith.PolynomialMeasure_10.PrimeAverages_1.fourier_cardinality_bound_1 w_arith.PolynomialMeasure_10.PrimeAverages_1.finset_bound_1 w_arith.PolynomialMeasure_10.PrimeAverages_1.torus_cardinality_estimate)
    w_arith.PolynomialMeasure_10.PrimeAverages_1.finite_measure_estimate_1 w_arith.PolynomialMeasure_10.PrimeAverages_1.cubic_fourier_moment_identity w_arith.PolynomialMeasure_10.PrimeAverages_1.gen_105 _ G' lift
    (w_arith.PolynomialMeasure_10.PrimeAverages_1.finite_prime_set_of_coordinates w_arith.PolynomialMeasure_10.dedekind_bound_theorem w_arith.PolynomialMeasure_10.PrimeAverages_1.exists_derivation_test_family K hP)

theorem multivariate_specialization_property_holds : w_arith.PolynomialMeasure_10.FinitePolynomialFamily_1.multivariate_specialization_property :=
  w_arith.PolynomialMeasure_10.FinitePolynomialFamily_1.specialization_of_expansion w_arith.PolynomialMeasure_10.FinitePolynomialFamily_1.polynomial_substitution_condition_6
    w_arith.PolynomialMeasure_10.FinitePolynomialFamily_1.polynomial_evaluation_estimate w_arith.PolynomialMeasure_10.FinitePolynomialFamily_1.polynomial_expansion_1

end w_arith.PolynomialMeasure_10.ResidueIdeals
