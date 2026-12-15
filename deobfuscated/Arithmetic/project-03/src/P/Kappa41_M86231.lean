import P.ComputableNumberFieldMatrix_M99597
import P.Kappa29_M51975
import P.ComputableFactorial_M41312
import P.ComplexTransformMatrixEstimate_M94934
import P.UniformIndependenceBoundOfFueterPolya_M72944
import P.LinearIndependenceOfCombinedBounds_M14150
import P.ZeroFamilyAdmissible_M37779
import P.FueterPolyaConjectureHolds_M93867
import P.PrimitiveRecursiveConditionHolds_M37572
import P.ComputableBlockSizeOfPrimitiveRecursio_M69720
import P.ComputableConstNat_M26400
import P.BlockSizeSpec_M62478
import P.ComputableZero_M93182
import P.RelativeHeightEqMulHeight_M19279
import P.FinitePlaceWeightEqSumLogNorm_M93868
import P.PluckerDotEqDet_M12232
import P.PackingIndexCountLe_M88289
import P.ComputableEntryBound_M87114
import P.WeightedSumLeMax_M94778
import P.IntegralMatrixEstimate_M73619
import P.HeightLeLogOfPlaceBound_M54177
import P.IndependenceBoundOfFiniteSets_M27516
import P.HouseProdLe_M21706
import P.AuxiliaryParameterEstimateOfVolumeBoun_M17975
import P.ArithmeticExpressionNonneg_M45646
import P.UniformParameterBoundsMono_M11975
import P.FueterPolyaConditionHolds_M29113
import P.OneMemWeightFiltration_M45667
import P.TotalDegreeSumLe_M22709
import P.ParameterSumLeHalfEighthPower_M99166
import P.PrimeMatrixConditionHolds_M96052
import P.FueterPolyaIntegralityConditionHolds_M18315
import P.InfinitePlaceLeExpBound_M83011
import P.ExistsIntegralApproximation_M80792
import P.SkipIndexEqSuccAbove_M04364
import P.FiniteNumberFieldStatement_M02023
import P.IntegerInvariantNonneg_M53038
import P.LogNatLe_M33021
import P.MatrixIndependenceConditionHolds_M40311
import P.IntegralConditionKappa_M88079
import P.OneLeAbsDiscr_M34399
import P.IntegralBoundOfFinsetBound_M59970
import P.OneLeVectorValueConsOne_M38814
import P.FinitePlaceVectorValueNonneg_M31308
import P.GaloisBound_M15129
import P.AbsoluteHeightConditionHolds_M89509
import P.MatrixRingProperty_M99845
import P.NumberFieldHeightConditionHolds_M43552
import P.AppendFinOfEqInr_M43046
import P.RelativeHeightEqMulHeight_M52709
import P.FormHeightNonneg_M40121
import P.IndependentEvaluationCriterion_M31271
import P.NumberFieldIdealConditionHolds_M32147
import P.FinitePlaceIntCastLeOne_M42497
import P.MulHeightAlgebraMapEqPowFinrank_M50812
import P.InfinitePlaceApplyNatCast_M93799
import P.GlobalAbsBoundHolds_M92155
import P.FinitePlaceVectorValueNonneg_M50041
import P.LogRatioSumBound_M23597
import P.FueterPolyaConditionHolds_M02406
import P.FinitePlaceSumLe_M45540
import P.IdealFamilyEstimate_M14853
import P.FinitePlaceVectorValueNonneg_M92829
import P.FiniteFamilyBoundHolds_M74456
import P.Kappa28_M25399
import P.ComputableDimensionConstant_M29449
import P.CombinedIndependenceBoundOfUniformEsti_M19986
import P.CoordinateNeZeroOfIntegerExponent_M42570
import P.ArithmeticMatrixConditionHolds_M06045
import P.PolynomialTransformConstant_M94946
import P.ObservableFiberInjective_M53157
import P.TruncateWittMapEval_M95407
import P.TeichmullerMonomialScaling_M54922
import P.PrimeSubmoduleProperty_M42606
import P.LiftedVariableMemWeightFiltrationOne_M56166
import P.FinCasesOneEqOne_M41875
import P.AbsoluteValueConditionHolds_M87411

namespace w_arith.Roth_1.Subspace_1
open w_arith.E

def kappa41_1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa30_1 (kappa29_1 (kappa31_1 constantZero_1 blockSize_1) kappa28_1)

def shifted_kappa_bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := transformed_degree_bound_1 kappa41_1

def kappa_based_dimension_max (n R d t : ℕ) : ℕ :=
  max (combined_effective_bound kappa41_1 kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1) (fun _ _ d => d) kappa36_1 n R d t) (matrix_dimension_bound_2 n)

theorem fueter_polya_polynomial_condition : multivariate_polynomial_conclusion :=
  polynomial_reduction_condition_17 prime_matrix_polynomial_identity polynomial_evaluation_condition_holds_2 polynomial_degree_condition_holds_14 prime_submodule_property
  prime_matrix_condition_holds multivariate_polynomial_hypothesis_holds_2 prime_matrix_filtration_estimate

theorem fueter_polya_independence_bound : five_parameter_bound_condition kappa28_1 :=
  number_field_independence_bound _ _ _ relation_presentation_condition_kappa25_holds
    (independence_bound_of_finite_sets (finite_bound_of_exp_and_log_bounds exists_integral_approximation_1 fueter_polya_integrality_condition_holds)
      packing_injectivity_condition_holds)
    (independence_bound_of_field_estimates_1 matrix_independence_1 finite_number_field_statement binary_packing_condition_holds) packing_bound_condition_holds pairing_polynomial_classification_holds fueter_polya_integrality_condition_holds

theorem packing_bound_of_auxiliary_estimate : ternary_uniform_bound_condition (kappa33_1 kappa32_1) :=
  lattice_bound_of_integral_estimate matrix_independence_condition_holds integral_condition_kappa

theorem finite_set_bound_at_kappa : absolute_value_bound_condition_3 kappa34_1 := adelic_bound_of_matrix_estimate matrix_independence_condition_holds

theorem packing_bound_of_degree_estimate : plucker_coordinate_span_principle (kappa35_1 kappa34_1) := integral_bound_of_finset_bound finite_set_bound_at_kappa

section

theorem prime_matrix_condition_37 : number_field_equation_condition :=
  polynomial_specialization_condition_holds_2 fueter_polya_polynomial_condition polynomial_relation_condition_holds_12 polynomial_coefficient_condition_holds_6 prime_matrix_condition_holds

theorem fueter_polya_bound_spec_holds : fueter_polya_bound_spec kappa41_1 :=
  fueter_polya_bound_of_independence zero_family_admissible block_size_spec finite_arithmetic_polynomial_result fueter_polya_condition_holds_2 matrix_entry_polynomial_total_degree_le
    multivariate_height_condition_holds fueter_polya_independence_bound (prime_matrix_condition_37) height_one_independence

theorem fueter_independence_bound : complex_transform_bound_condition shifted_kappa_bound := ideal_linear_independence_bound _ (fueter_polya_bound_spec_holds)

theorem combined_bound_linear_independence : effective_subspace_bound_2 (combined_effective_bound shifted_kappa_bound kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1) (fun _ _ d => d) kappa36_1) :=
  arithmetic_bound_of_matrix_estimates (fueter_independence_bound) absolute_value_condition_holds_4 global_abs_bound_holds absolute_height_condition_holds_4 finite_set_bound_at_kappa packing_bound_of_auxiliary_estimate matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate absolute_height_hypothesis_holds packing_bound_of_degree_estimate uniform_absolute_value_condition_holds number_field_submodule_bound_1 explicit_prime_polynomial_bound
    kappa_integrality

theorem linear_independence_estimate_2 : exists_effective_subspace_bound_of_two_le := fun n R d t hn => ⟨_, combined_bound_linear_independence n R d t hn⟩

theorem fueter_polya_independence : effective_subspace_bound (aggregate_estimate shifted_kappa_bound kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1) (fun _ _ d => d) kappa36_1 pairing_degree_bound_2) :=
  combined_finite_set_bound (fueter_independence_bound) absolute_value_condition_holds_4 global_abs_bound_holds absolute_height_condition_holds_4 finite_set_bound_at_kappa packing_bound_of_auxiliary_estimate matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate absolute_height_hypothesis_holds packing_bound_of_degree_estimate uniform_absolute_value_condition_holds number_field_submodule_bound_1 explicit_prime_polynomial_bound
    kappa_integrality number_field_abs_val_bound galois_bound
    residue_action_condition_holds place_bound_condition_holds_1 integer_ring_log_estimate_1

theorem linear_independence_bound_2 : effective_subspace_bound_3 := fun n R d t hn => ⟨_, fueter_polya_independence n R d t hn⟩

theorem combined_bound_submodule_condition : uniform_effective_subspace_bounds (combined_effective_bound shifted_kappa_bound kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1) (fun _ _ d => d) kappa36_1) submodule_rank_bound_1 :=
  complex_transform_matrix_estimate (fueter_independence_bound) absolute_value_condition_holds_4 number_field_submodule_criterion absolute_height_condition_holds_4 finite_set_bound_at_kappa packing_bound_of_auxiliary_estimate matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate absolute_height_hypothesis_holds packing_bound_of_degree_estimate number_field_submodule_condition_holds number_field_submodule_bound_1
    explicit_prime_polynomial_bound kappa_integrality number_field_ideal_condition_holds_1

theorem linear_independence_reduction : exists_uniform_effective_subspace_bound :=
  ⟨submodule_rank_bound_1, fun n R d t hn => ⟨_, combined_bound_submodule_condition n R d t hn⟩⟩

theorem combined_bound_matrix_condition : combined_independence_bound (combined_effective_bound kappa41_1 kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1) (fun _ _ d => d) kappa36_1) matrix_dimension_bound_2 :=
  combined_independence_bound_of_fueter_polya (fueter_polya_bound_spec_holds) arithmetic_matrix_condition_holds_2 combined_independence_bound_of_uniform_estimates absolute_height_condition_holds_4 finite_set_bound_at_kappa packing_bound_of_auxiliary_estimate matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate absolute_height_hypothesis_holds packing_bound_of_degree_estimate number_field_submodule_condition_holds
    number_field_submodule_bound_1 explicit_prime_polynomial_bound kappa_integrality

theorem linear_independence_criterion_1 : linear_forms_height_condition :=
  ⟨matrix_dimension_bound_2, fun n R d t hn => ⟨_, combined_bound_matrix_condition n R d t hn⟩⟩

theorem effective_linear_independence_bound : linear_form_family_bound_spec (kappa_based_dimension_max) :=
  height_bound_of_matrix_estimates (fueter_polya_bound_spec_holds) arithmetic_matrix_condition_holds_2 combined_independence_bound_of_uniform_estimates absolute_height_condition_holds_4 finite_set_bound_at_kappa packing_bound_of_auxiliary_estimate matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate absolute_height_hypothesis_holds packing_bound_of_degree_estimate number_field_submodule_condition_holds
    number_field_submodule_bound_1 explicit_prime_polynomial_bound kappa_integrality number_field_ideal_condition_holds_1

theorem linear_independence_condition_13 : independent_forms_condition := fun n R d t hn => ⟨_, effective_linear_independence_bound n R d t hn⟩

theorem fueter_polya_classification : linear_independence_bound_spec (kappa39_1 kappa41_1 kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1) kappa36_1) :=
  fueter_polya_bound_of_estimates (fueter_polya_bound_spec_holds) arithmetic_matrix_condition_holds_2 integral_matrix_property absolute_height_condition_holds_4 finite_set_bound_at_kappa packing_bound_of_auxiliary_estimate matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate absolute_height_hypothesis_holds packing_bound_of_degree_estimate kappa_integrality
    arithmetic_matrix_condition_holds

theorem linear_independence_auxiliary_estimate : linear_forms_degree_condition := fun n d t hn => ⟨_, fueter_polya_classification n d t hn⟩

theorem computable_packing_composition : uniform_independence_bound (kappa40_1 (kappa39_1 kappa41_1 kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1) kappa36_1)) :=
  uniform_independence_bound_of_fueter_polya (fueter_polya_classification) packing_polynomial_condition_holds fueter_polya_conjecture_holds fueter_polya_condition_holds_1
    fueter_polya_conjecture_holds_3

theorem linear_independence_special_case : linear_forms_approximation_condition := fun n d t hn => ⟨_, computable_packing_composition n d t hn⟩

theorem finite_set_linear_independence : effective_independence_condition (composite_arithmetic_bound (kappa_based_dimension_max) ideal_count_bound_2) :=
  linear_independence_of_combined_bounds (effective_linear_independence_bound) ideal_family_estimate finite_set_field_bound finite_family_bound_holds fueter_polya_conjecture_holds_3

theorem linear_independence_uniform_bound : linear_forms_rank_condition := fun n q d t hn => ⟨_, finite_set_linear_independence n q d t hn⟩

end

theorem computable_pairing_degree_bound : Computable blockSize_1 := MultiplicativeMajorantFamily.computable_block_size_of_primitive_recursion MultiplicativeMajorantFamily.primitive_recursive_condition_holds MultiplicativeMajorantFamily.primitive_recursion_condition_holds

theorem computable_block_bound_2 : Computable (kappa31_1 constantZero_1 blockSize_1) :=
  show Computable fun k => (constantZero_1 (blockSize_1 k) + 1) * (blockSize_1 k + 1) from
    coeff_mul_sub_extremes_mem (add_residue_representatives (w_arith.Roth_1.computable_zero.comp computable_pairing_degree_bound) (computable_const_nat 1)) (add_residue_representatives computable_pairing_degree_bound (computable_const_nat 1))

theorem computable_fst_choose_two : Computable fun p : ℕ × ℕ × ℕ => p.1.choose 2 :=
  (computable_nat_div (coeff_mul_sub_extremes_mem Computable.fst (computable_nat_sub Computable.fst (computable_const_nat 1))) (computable_const_nat 2)).of_eq
    fun p => (Nat.choose_two_right p.1).symm

theorem computable_kappa : Computable fun p : ℕ × ℕ × ℕ => kappa34_1 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 6 * ((p.1 + 1) ^ 2 * (p.2.2 + 1) ^ 2 * (p.2.1 ^ p.1 + p.2.2 + 2)) from
    coeff_mul_sub_extremes_mem (computable_const_nat 6) (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (cartier_operator_pow_sub_pow (add_residue_representatives Computable.fst (computable_const_nat 1)) (computable_const_nat 2))
      (cartier_operator_pow_sub_pow (add_residue_representatives (Computable.snd.comp Computable.snd) (computable_const_nat 1)) (computable_const_nat 2)))
      (add_residue_representatives (add_residue_representatives (cartier_operator_pow_sub_pow (Computable.fst.comp Computable.snd) Computable.fst) (Computable.snd.comp Computable.snd))
        (computable_const_nat 2)))

theorem computable_auxiliary_triple_bound :
    Computable fun p : ℕ × ℕ × ℕ => kappa33_1 kappa32_1 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 2 ^ p.1 * p.1 + p.1 ^ 2 + p.1 * (2 * p.2.2 * (p.2.2 + 1)) from
    add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (cartier_operator_pow_sub_pow (computable_const_nat 2) Computable.fst) Computable.fst) (cartier_operator_pow_sub_pow Computable.fst (computable_const_nat 2)))
      (coeff_mul_sub_extremes_mem Computable.fst (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) (Computable.snd.comp Computable.snd))
        (add_residue_representatives (Computable.snd.comp Computable.snd) (computable_const_nat 1))))

theorem computable_composite_triple_bound : Computable fun p : ℕ × ℕ × ℕ => kappa35_1 kappa34_1 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ =>
      p.1 * kappa34_1 p.1 p.2.1 p.2.2 + 16 * (p.2.1 ^ p.1 + 1) * 2 ^ p.1 * (p.1 + 1) ^ 3 from
    add_residue_representatives (coeff_mul_sub_extremes_mem Computable.fst computable_kappa)
      (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 16) (add_residue_representatives (cartier_operator_pow_sub_pow (Computable.fst.comp Computable.snd) Computable.fst) (computable_const_nat 1)))
        (cartier_operator_pow_sub_pow (computable_const_nat 2) Computable.fst)) (cartier_operator_pow_sub_pow (add_residue_representatives Computable.fst (computable_const_nat 1)) (computable_const_nat 3)))

theorem computable_ideal_bound_1 : Computable fun p : ℕ × ℕ => ideal_count_bound_2 p.1 p.2 :=
  show Computable fun p : ℕ × ℕ => 2 * (p.1 + 1).factorial * p.2 ^ (p.1 + 2) from
    coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) (computable_factorial_3 (add_residue_representatives Computable.fst (computable_const_nat 1)))) (cartier_operator_pow_sub_pow Computable.snd (add_residue_representatives Computable.fst (computable_const_nat 2)))

theorem computable_final_bound : Computable kappa36_1 :=
  show Computable fun d : ℕ => 2 * d + 2 from add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) Computable.id) (computable_const_nat 2)

theorem computable_core_bound : Computable pairing_degree_bound_2 :=
  show Computable fun d : ℕ => 2 * d.factorial ^ 2 + 2 * d.factorial * d ^ 2 * (d + 2) from
    add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) (cartier_operator_pow_sub_pow (computable_factorial_3 Computable.id) (computable_const_nat 2)))
      (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) (computable_factorial_3 Computable.id)) (cartier_operator_pow_sub_pow Computable.id (computable_const_nat 2)))
        (add_residue_representatives Computable.id (computable_const_nat 2)))

theorem computable_third_projection : Computable fun p : ℕ × ℕ × ℕ => (fun _ _ d => d) p.1 p.2.1 p.2.2 :=
  Computable.snd.comp Computable.snd

section

theorem computable_kappa_1 :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => kappa41_1 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  primitive_recursion_condition_holds_1 _ kappa28_1 computable_block_bound_2 computable_bound_spec_1

theorem computable_five_parameter_bound :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => shifted_kappa_bound p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  add_residue_representatives (computable_five_parameter_bound_1 (C := kappa41_1) computable_kappa_1 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
        (computable_const_nat 1))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
    (coeff_mul_sub_extremes_mem (computable_const_nat 2) (add_residue_representatives (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (computable_const_nat 1)))

theorem computable_kappa_bound_on_triples :
    Computable fun p : ℕ × ℕ × ℕ => kappa39_1 kappa41_1 kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1) kappa36_1 p.1 p.2.1 p.2.2 :=
  computable_of_computable_components (Cₛ := fun _ _ _ => 0) computable_kappa_1 computable_kappa computable_auxiliary_triple_bound computable_composite_triple_bound (Computable.const 0) computable_final_bound Computable.fst
    (add_residue_representatives Computable.fst (computable_const_nat 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)

theorem computable_four_variable_bound :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => kappa_based_dimension_max p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  Primrec.nat_max.to_comp.comp
    (computable_of_computable_components computable_kappa_1 computable_kappa computable_auxiliary_triple_bound computable_composite_triple_bound computable_third_projection computable_final_bound Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    (computable_number_field_matrix.comp Computable.fst)


theorem computability_criterion : effective_subspace_condition :=
  computable_transform_family computable_five_parameter_bound computable_kappa computable_auxiliary_triple_bound computable_composite_triple_bound computable_third_projection computable_final_bound (fueter_independence_bound) absolute_value_condition_holds_4 global_abs_bound_holds
    absolute_height_condition_holds_4 finite_set_bound_at_kappa packing_bound_of_auxiliary_estimate matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate absolute_height_hypothesis_holds packing_bound_of_degree_estimate uniform_absolute_value_condition_holds number_field_submodule_bound_1 explicit_prime_polynomial_bound kappa_integrality

theorem fueter_polya_computable : exists_computable_subspace_bound :=
  computable_transform_bound computable_five_parameter_bound computable_kappa computable_auxiliary_triple_bound computable_composite_triple_bound computable_third_projection computable_final_bound computable_core_bound (fueter_independence_bound) absolute_value_condition_holds_4 global_abs_bound_holds
    absolute_height_condition_holds_4 finite_set_bound_at_kappa packing_bound_of_auxiliary_estimate matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate absolute_height_hypothesis_holds packing_bound_of_degree_estimate uniform_absolute_value_condition_holds number_field_submodule_bound_1 explicit_prime_polynomial_bound kappa_integrality
    number_field_abs_val_bound galois_bound residue_action_condition_holds place_bound_condition_holds_1
    integer_ring_log_estimate_1

theorem effective_subspace_theorem_holds : effective_subspace_theorem :=
  computable_submodule_bound computable_five_parameter_bound computable_kappa computable_auxiliary_triple_bound computable_composite_triple_bound computable_third_projection computable_final_bound (fueter_independence_bound) absolute_value_condition_holds_4 number_field_submodule_criterion
    absolute_height_condition_holds_4 finite_set_bound_at_kappa packing_bound_of_auxiliary_estimate matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate absolute_height_hypothesis_holds packing_bound_of_degree_estimate number_field_submodule_condition_holds number_field_submodule_bound_1 explicit_prime_polynomial_bound kappa_integrality
    number_field_ideal_condition_holds_1

theorem computability_reduction : uniform_independence_condition_1 :=
  computable_recursive_combination computable_kappa_1 computable_kappa computable_auxiliary_triple_bound computable_composite_triple_bound computable_third_projection computable_final_bound (fueter_polya_bound_spec_holds) arithmetic_matrix_condition_holds_2
    combined_independence_bound_of_uniform_estimates absolute_height_condition_holds_4 finite_set_bound_at_kappa packing_bound_of_auxiliary_estimate matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate absolute_height_hypothesis_holds packing_bound_of_degree_estimate number_field_submodule_condition_holds number_field_submodule_bound_1 explicit_prime_polynomial_bound
    kappa_integrality

theorem computable_bound_exists : uniform_linear_form_condition :=
  ⟨fun p => kappa_based_dimension_max p.1 p.2.1 p.2.2.1 p.2.2.2, computable_four_variable_bound, effective_linear_independence_bound⟩

theorem packing_bound_computable : exists_computable_independence_bound_1 :=
  ⟨fun p => kappa39_1 kappa41_1 kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1) kappa36_1 p.1 p.2.1 p.2.2, computable_kappa_bound_on_triples, fueter_polya_classification⟩

theorem computability_condition_23 : arithmetic_independence_condition :=
  ⟨fun p => kappa40_1 (kappa39_1 kappa41_1 kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1) kappa36_1) p.1 p.2.1 p.2.2,
    add_residue_representatives (computable_ternary_comp (C := kappa39_1 kappa41_1 kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1) kappa36_1) (computable_kappa_bound_on_triples) Computable.fst
        (Computable.fst.comp Computable.snd)
        (coeff_mul_sub_extremes_mem (add_residue_representatives (Computable.snd.comp Computable.snd) (computable_const_nat 1)) (add_residue_representatives computable_fst_choose_two (computable_const_nat 1))))
      (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) Computable.fst) Computable.fst),
    computable_packing_composition⟩

set_option maxHeartbeats 2000000 in
theorem linear_independence_of_computable_bounds {C_c : ℕ → ℕ → ℕ} (hP : finite_family_bound_condition C_c) (hc : Computable fun p : ℕ × ℕ => C_c p.1 p.2) :
    number_field_linear_independence := by
  have hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => kappa_based_dimension_max p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1) :=
    computable_four_argument_comp (C := kappa_based_dimension_max) computable_four_variable_bound Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) (Computable.snd.comp (Computable.snd.comp Computable.snd))) (computable_const_nat 1))
  have hB : Computable fun p : ℕ × ℕ × ℕ × ℕ => 2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1 :=
    add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) (add_residue_representatives (Computable.snd.comp (Computable.snd.comp Computable.snd)) (computable_const_nat 1)))
      (hc.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))) (computable_const_nat 1)
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      max (kappa_based_dimension_max p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1)) (2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1) :=
    Primrec.nat_max.to_comp.comp hA hB
  have hM' : Computable fun p : ℕ × ℕ × ℕ × ℕ => composite_arithmetic_bound kappa_based_dimension_max C_c p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    hM.of_eq fun p => by unfold composite_arithmetic_bound; rfl
  exact ⟨_, hM', linear_independence_of_combined_bounds effective_linear_independence_bound hP finite_set_field_bound finite_family_bound_holds fueter_polya_conjecture_holds_3⟩

theorem number_field_linear_independence_holds : number_field_linear_independence := linear_independence_of_computable_bounds ideal_family_estimate computable_ideal_bound_1

end

end w_arith.Roth_1.Subspace_1
