import P.UniformIndependenceBoundOfFueterPolya_M56208
import P.LinearIndependenceOfCombinedBounds_M43398
import P.ComputableBlockSizeOfPrimitiveRecursio_M69720
import P.PrimitiveRecursiveConditionHolds_M37572
import P.RelativeHeightEqMulHeight_M16913
import P.FinitePlaceWeightEqSumLogNorm_M52765
import P.PluckerDotEqDet_M35142
import P.PackingIndexCountLe_M19411
import P.WeightedSumLeMax_M52901
import P.IntegralMatrixEstimate_M60423
import P.IndependenceBoundOfFiniteSets_M67325
import P.AuxiliaryParameterEstimateOfVolumeBoun_M49346
import P.ArithmeticExpressionNonneg_M46913
import P.UniformParameterBoundsMono_M67618
import P.FueterPolyaConditionHolds_M12414
import P.OneMemWeightFiltration_M49762
import P.TotalDegreeSumLe_M20152
import P.ParameterSumLeHalfEighthPower_M98566
import P.InfinitePlaceLeExpBound_M09804
import P.ExistsIntegralApproximation_M70568
import P.SkipIndexEqSuccAbove_M71213
import P.FiniteNumberFieldStatement_M40421
import P.IntegerInvariantNonneg_M57086
import P.LogNatLe_M52152
import P.MatrixIndependenceConditionHolds_M39416
import P.OneLeAbsDiscr_M71222
import P.IntegralBoundOfFinsetBound_M19507
import P.OneLeVectorValueConsOne_M85444
import P.GaloisBound_M63685
import P.AppendFinOfEqInr_M92495
import P.FormHeightNonneg_M25325
import P.IndependentEvaluationCriterion_M63654
import P.FinitePlaceIntCastLeOne_M77880
import P.MulHeightAlgebraMapEqPowFinrank_M41964
import P.InfinitePlaceApplyNatCast_M42130
import P.GlobalAbsBoundHolds_M49589
import P.LogRatioSumBound_M24328
import P.FueterPolyaConditionHolds_M03347
import P.FinitePlaceSumLe_M08104
import P.IdealFamilyEstimate_M64674
import P.FinitePlaceVectorValueNonneg_M10590
import P.FiniteFamilyBoundHolds_M53338
import P.ComputableDimensionConstant_M59566
import P.CoordinateNeZeroOfIntegerExponent_M64803
import P.ArithmeticMatrixConditionHolds_M28638
import P.WeightedPolynomialSubmoduleAntitone_M58368
import P.ObservableFiberInjective_M89810
import P.TeichmullerMonomialScaling_M44472
import P.PrimeSubmoduleProperty_M71628
import P.LiftedVariableMemWeightFiltrationOne_M82449
import P.FinCasesOneEqOne_M58293
import P.AbsoluteValueConditionHolds_M74306
import P.PrimitiveRecursiveConditionHolds_M37572
import P.PrimitiveRecursiveBoundSpec_M68965

namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open w_arith.E

def arithmetic_complexity_bound_1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := kappa30_1
    (kappa29_1 (kappa31_1 natural_parameter_bound_1 ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds)
    kappa28_1)

def computable_packing_bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ := transformed_degree_bound_1 arithmetic_complexity_bound_1

def complexity_dimension_max (n R d t : ℕ) : ℕ :=
  max (combined_effective_bound arithmetic_complexity_bound_1 kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1) (fun _ _ d =>
      d) kappa36_1 n R d t) (matrix_dimension_bound_2 n)

theorem computable_polynomial_estimate_2 : multivariate_polynomial_conclusion :=
  polynomial_support_estimate prime_matrix_polynomial_identity polynomial_evaluation_condition_holds_2 polynomial_degree_condition_holds_14
      prime_submodule_property
  prime_matrix_condition_holds multivariate_polynomial_hypothesis_holds_2 prime_matrix_filtration_estimate

theorem fueter_polya_independence_bound : five_parameter_bound_condition kappa28_1 :=
  number_field_independence_bound _ _ _ relation_presentation_condition_kappa25_holds
    (independence_bound_of_finite_sets (finite_bound_of_exp_and_log_bounds exists_integral_approximation_1 fueter_polya_integrality_condition_holds)
      packing_injectivity_condition_holds)
    (independence_bound_of_field_estimates_1 matrix_independence_1 finite_number_field_statement binary_packing_condition_holds) packing_bound_condition_holds
        pairing_polynomial_classification_holds fueter_polya_integrality_condition_holds

theorem combined_kappa_spec : uniform_height_estimate_1 (kappa33_1 kappa32_1) :=
  lattice_bound_of_integral_estimate matrix_independence_condition_holds integral_condition_kappa

theorem kappa_bound_holds : uniform_absolute_bound_condition kappa34_1 := adelic_bound_of_matrix_estimate matrix_independence_condition_holds

theorem eq_of_coefficient_map_eq : uniform_ternary_bound_spec (kappa35_1 kappa34_1) := integral_bound_of_finset_bound kappa_bound_holds

section

theorem effective_prime_matrix_bound : number_field_equation_condition :=
  polynomial_specialization_condition_holds_2 computable_polynomial_estimate_2 polynomial_relation_condition_holds_12 polynomial_coefficient_condition_holds_6 prime_matrix_condition_holds

theorem computable_packing_bound_spec : fueter_polya_bound_spec arithmetic_complexity_bound_1 :=
  fueter_polya_bound_of_independence primitive_recursive_bound_spec ArithmeticCoefficients.pairing_degree_block_size
      finite_arithmetic_polynomial_result fueter_polya_condition_holds_2
      matrix_entry_polynomial_total_degree_le
    multivariate_height_condition_holds fueter_polya_independence_bound (effective_prime_matrix_bound)
        height_one_independence

theorem effective_linear_independence_bound_1 : complex_transform_bound_condition computable_packing_bound := ideal_linear_independence_bound _ (computable_packing_bound_spec)

theorem effective_independence_bound : effective_subspace_bound_2 (combined_effective_bound computable_packing_bound kappa34_1 (kappa33_1
    kappa32_1) (kappa35_1 kappa34_1) (fun _ _ d => d) kappa36_1) :=
  arithmetic_bound_of_matrix_estimates (effective_linear_independence_bound_1) absolute_value_condition_holds_4 global_abs_bound_holds absolute_height_condition_holds_4 kappa_bound_holds
      combined_kappa_spec matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate absolute_height_hypothesis_holds eq_of_coefficient_map_eq
          uniform_absolute_value_condition_holds number_field_submodule_bound_1 explicit_prime_polynomial_bound
    kappa_integrality

theorem number_field_independence_bound_2 : exists_effective_subspace_bound_of_two_le := fun n R d t hn => ⟨_, effective_independence_bound n R d t hn⟩

theorem auxiliary_independence_estimate : effective_subspace_bound (aggregate_estimate computable_packing_bound kappa34_1 (kappa33_1
    kappa32_1) (kappa35_1 kappa34_1) (fun _ _ d => d) kappa36_1 pairing_degree_bound_2) :=
  combined_finite_set_bound (effective_linear_independence_bound_1) absolute_value_condition_holds_4 global_abs_bound_holds absolute_height_condition_holds_4 kappa_bound_holds
      combined_kappa_spec matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate absolute_height_hypothesis_holds eq_of_coefficient_map_eq
          uniform_absolute_value_condition_holds number_field_submodule_bound_1 explicit_prime_polynomial_bound
    kappa_integrality number_field_abs_val_bound galois_bound
    residue_action_condition_holds place_bound_condition_holds_1 integer_ring_log_estimate_1

theorem linear_independence_estimate_3 : effective_subspace_bound_3 := fun n R d t hn => ⟨_, auxiliary_independence_estimate n R d t hn⟩

theorem combined_independence_estimate : uniform_effective_subspace_bounds (combined_effective_bound computable_packing_bound kappa34_1 (kappa33_1
    kappa32_1) (kappa35_1 kappa34_1) (fun _ _ d => d) kappa36_1) submodule_rank_bound_1 :=
  complex_transform_matrix_estimate (effective_linear_independence_bound_1) absolute_value_condition_holds_4 number_field_submodule_criterion absolute_height_condition_holds_4 kappa_bound_holds
      combined_kappa_spec matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate absolute_height_hypothesis_holds eq_of_coefficient_map_eq
          number_field_submodule_condition_holds number_field_submodule_bound_1
    explicit_prime_polynomial_bound kappa_integrality number_field_ideal_condition_holds_1

theorem number_field_independence_criterion : exists_uniform_effective_subspace_bound :=
  ⟨submodule_rank_bound_1, fun n R d t hn => ⟨_, combined_independence_estimate n R d t hn⟩⟩

theorem reduced_independence_bound : combined_independence_bound (combined_effective_bound arithmetic_complexity_bound_1 kappa34_1
    (kappa33_1 kappa32_1) (kappa35_1 kappa34_1) (fun _ _ d => d) kappa36_1) matrix_dimension_bound_2 :=
  combined_independence_bound_of_fueter_polya (computable_packing_bound_spec) arithmetic_matrix_condition_holds_2 combined_independence_bound_of_uniform_estimates absolute_height_condition_holds_4
      kappa_bound_holds combined_kappa_spec matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate absolute_height_hypothesis_holds
          eq_of_coefficient_map_eq number_field_submodule_condition_holds
    number_field_submodule_bound_1 explicit_prime_polynomial_bound kappa_integrality

theorem independence_base_case : linear_forms_height_condition :=
  ⟨matrix_dimension_bound_2, fun n R d t hn => ⟨_, reduced_independence_bound n R d t hn⟩⟩

theorem number_field_independence_bound_1 : linear_form_family_bound_spec (complexity_dimension_max) :=
  height_bound_of_matrix_estimates (computable_packing_bound_spec) arithmetic_matrix_condition_holds_2 combined_independence_bound_of_uniform_estimates absolute_height_condition_holds_4
      kappa_bound_holds combined_kappa_spec matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate absolute_height_hypothesis_holds
          eq_of_coefficient_map_eq number_field_submodule_condition_holds
    number_field_submodule_bound_1 explicit_prime_polynomial_bound kappa_integrality number_field_ideal_condition_holds_1

theorem independence_reduction : independent_forms_condition := fun n R d t hn => ⟨_, number_field_independence_bound_1 n R d t hn⟩

theorem composite_bound_spec : linear_independence_bound_spec (kappa39_1 arithmetic_complexity_bound_1 kappa34_1
    (kappa33_1 kappa32_1) (kappa35_1 kappa34_1) kappa36_1) :=
  fueter_polya_bound_of_estimates (computable_packing_bound_spec) arithmetic_matrix_condition_holds_2 integral_matrix_property absolute_height_condition_holds_4
      kappa_bound_holds combined_kappa_spec matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate absolute_height_hypothesis_holds
          eq_of_coefficient_map_eq kappa_integrality
    arithmetic_matrix_condition_holds

theorem linear_independence_bound_3 : linear_forms_degree_condition := fun n d t hn => ⟨_, composite_bound_spec n d t hn⟩

theorem kappa_independence_bound_spec : uniform_independence_bound (kappa40_1 (kappa39_1 arithmetic_complexity_bound_1 kappa34_1 (kappa33_1
    kappa32_1) (kappa35_1 kappa34_1) kappa36_1)) :=
  uniform_independence_bound_of_fueter_polya (composite_bound_spec) packing_polynomial_condition_holds
      fueter_polya_conjecture_holds fueter_polya_condition_holds_1
    fueter_polya_conjecture_holds_3

theorem independence_auxiliary_estimate : linear_forms_approximation_condition := fun n d t hn => ⟨_, kappa_independence_bound_spec n d t hn⟩

theorem finite_ideal_independence : effective_independence_condition (composite_arithmetic_bound (complexity_dimension_max) ideal_count_bound_2) :=
  linear_independence_of_combined_bounds (number_field_independence_bound_1) ideal_family_estimate finite_set_field_bound
      finite_family_bound_holds fueter_polya_conjecture_holds_3

theorem number_field_independence_estimate : linear_forms_rank_condition := fun n q d t hn => ⟨_, finite_ideal_independence n q d t hn⟩

end

theorem computable_pairing_degree_bound : Computable ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds := MultiplicativeMajorantFamily.computable_block_size_of_primitive_recursion MultiplicativeMajorantFamily.primitive_recursive_condition_holds
    MultiplicativeMajorantFamily.primitive_recursion_condition_holds

theorem computable_pairing_constant : Computable (kappa31_1 natural_parameter_bound_1
    ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds) :=
  show Computable
      fun k => (natural_parameter_bound_1 (ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k) + 1) *
        (ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k + 1) from
    coeff_mul_sub_extremes_mem (add_residue_representatives (primrec_nat_bound.to_comp.comp computable_pairing_degree_bound) (computable_const_nat 1)) (add_residue_representatives computable_pairing_degree_bound
        (computable_const_nat 1))

theorem computable_fst_choose_two : Computable fun p : ℕ × ℕ × ℕ => p.1.choose 2 :=
  (computable_nat_div (coeff_mul_sub_extremes_mem Computable.fst (computable_nat_sub Computable.fst (computable_const_nat 1))) (computable_const_nat 2)).of_eq
    fun p => (Nat.choose_two_right p.1).symm

theorem computable_kappa : Computable fun p : ℕ × ℕ × ℕ => kappa34_1 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 6 * ((p.1 + 1) ^ 2 * (p.2.2 + 1) ^ 2 * (p.2.1 ^ p.1 + p.2.2
      + 2)) from
    coeff_mul_sub_extremes_mem (computable_const_nat 6) (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (cartier_operator_pow_sub_pow (add_residue_representatives Computable.fst (computable_const_nat 1)) (computable_const_nat 2))
      (cartier_operator_pow_sub_pow (add_residue_representatives (Computable.snd.comp Computable.snd) (computable_const_nat 1)) (computable_const_nat 2)))
      (add_residue_representatives (add_residue_representatives (cartier_operator_pow_sub_pow (Computable.fst.comp Computable.snd) Computable.fst) (Computable.snd.comp
          Computable.snd))
        (computable_const_nat 2)))

theorem computable_auxiliary_triple_bound :
    Computable fun p : ℕ × ℕ × ℕ => kappa33_1 kappa32_1 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ => 2 ^ p.1 * p.1 + p.1 ^ 2 + p.1 * (2 * p.2.2 * (p.2.2 +
      1)) from
    add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (cartier_operator_pow_sub_pow (computable_const_nat 2) Computable.fst) Computable.fst) (cartier_operator_pow_sub_pow Computable.fst (computable_const_nat 2)))
      (coeff_mul_sub_extremes_mem Computable.fst (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) (Computable.snd.comp Computable.snd))
        (add_residue_representatives (Computable.snd.comp Computable.snd) (computable_const_nat 1))))

theorem computable_composite_triple_bound : Computable fun p : ℕ × ℕ × ℕ => kappa35_1 kappa34_1 p.1 p.2.1 p.2.2 :=
  show Computable fun p : ℕ × ℕ × ℕ =>
      p.1 * kappa34_1 p.1 p.2.1 p.2.2 + 16 * (p.2.1 ^ p.1 + 1) * 2 ^ p.1 * (p.1 + 1) ^ 3 from
    add_residue_representatives (coeff_mul_sub_extremes_mem Computable.fst computable_kappa)
      (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 16) (add_residue_representatives (cartier_operator_pow_sub_pow (Computable.fst.comp Computable.snd) Computable.fst)
          (computable_const_nat 1)))
        (cartier_operator_pow_sub_pow (computable_const_nat 2) Computable.fst)) (cartier_operator_pow_sub_pow (add_residue_representatives Computable.fst (computable_const_nat 1)) (computable_const_nat 3)))

theorem computable_ideal_bound_1 : Computable fun p : ℕ × ℕ => ideal_count_bound_2 p.1 p.2 :=
  show Computable fun p : ℕ × ℕ => 2 * (p.1 + 1).factorial * p.2 ^ (p.1 + 2) from
    coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) (computable_factorial_3 (add_residue_representatives Computable.fst (computable_const_nat 1)))) (cartier_operator_pow_sub_pow Computable.snd
        (add_residue_representatives Computable.fst (computable_const_nat 2)))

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

theorem computable_five_parameter_function :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => arithmetic_complexity_bound_1 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  primitive_recursion_condition_holds_1 _ kappa28_1 computable_pairing_constant computable_bound_spec_1

theorem computable_five_variable_bound :
    Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => computable_packing_bound p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  add_residue_representatives (computable_five_parameter_bound_1 (C := arithmetic_complexity_bound_1) computable_five_parameter_function Computable.fst (Computable.fst.comp
      Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
          Computable.snd))))
        (computable_const_nat 1))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))
    (coeff_mul_sub_extremes_mem (computable_const_nat 2) (add_residue_representatives (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
      (computable_const_nat 1)))

theorem computable_kappa_triple :
    Computable fun p : ℕ × ℕ × ℕ => kappa39_1 arithmetic_complexity_bound_1 kappa34_1 (kappa33_1
        kappa32_1) (kappa35_1 kappa34_1) kappa36_1 p.1 p.2.1 p.2.2 :=
  computable_of_computable_components (Cₛ := fun _ _ _ => 0) computable_five_parameter_function computable_kappa computable_auxiliary_triple_bound
      computable_composite_triple_bound (Computable.const 0) computable_final_bound Computable.fst
    (add_residue_representatives Computable.fst (computable_const_nat 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp
        Computable.snd)

theorem computable_four_argument_bound :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => complexity_dimension_max p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  Primrec.nat_max.to_comp.comp
    (computable_of_computable_components computable_five_parameter_function computable_kappa computable_auxiliary_triple_bound computable_composite_triple_bound computable_third_projection
        computable_final_bound Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp
          Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    (computable_number_field_matrix.comp Computable.fst)

theorem computable_independence_bound : effective_subspace_condition :=
  computable_transform_family computable_five_variable_bound computable_kappa computable_auxiliary_triple_bound computable_composite_triple_bound
      computable_third_projection computable_final_bound (effective_linear_independence_bound_1) absolute_value_condition_holds_4 global_abs_bound_holds
    absolute_height_condition_holds_4 kappa_bound_holds combined_kappa_spec matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate
        absolute_height_hypothesis_holds eq_of_coefficient_map_eq uniform_absolute_value_condition_holds number_field_submodule_bound_1 explicit_prime_polynomial_bound
            kappa_integrality

theorem computable_subspace_parameters : exists_computable_subspace_bound :=
  computable_transform_bound computable_five_variable_bound computable_kappa computable_auxiliary_triple_bound computable_composite_triple_bound
      computable_third_projection
      computable_final_bound computable_core_bound (effective_linear_independence_bound_1) absolute_value_condition_holds_4
          global_abs_bound_holds
    absolute_height_condition_holds_4 kappa_bound_holds combined_kappa_spec matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate
        absolute_height_hypothesis_holds eq_of_coefficient_map_eq uniform_absolute_value_condition_holds number_field_submodule_bound_1 explicit_prime_polynomial_bound
            kappa_integrality
    number_field_abs_val_bound galois_bound residue_action_condition_holds
        place_bound_condition_holds_1
    integer_ring_log_estimate_1

theorem effective_subspace_theorem_1 : effective_subspace_theorem :=
  computable_submodule_bound computable_five_variable_bound computable_kappa computable_auxiliary_triple_bound computable_composite_triple_bound
      computable_third_projection computable_final_bound (effective_linear_independence_bound_1) absolute_value_condition_holds_4 number_field_submodule_criterion
    absolute_height_condition_holds_4 kappa_bound_holds combined_kappa_spec matrix_ring_property number_field_height_condition_holds_2 matrix_absolute_value_estimate
        absolute_height_hypothesis_holds eq_of_coefficient_map_eq number_field_submodule_condition_holds number_field_submodule_bound_1
            explicit_prime_polynomial_bound kappa_integrality
    number_field_ideal_condition_holds_1

theorem computable_subspace_bound : uniform_independence_condition_1 :=
  computable_recursive_combination computable_five_parameter_function computable_kappa computable_auxiliary_triple_bound computable_composite_triple_bound
      computable_third_projection computable_final_bound (computable_packing_bound_spec) arithmetic_matrix_condition_holds_2
    combined_independence_bound_of_uniform_estimates absolute_height_condition_holds_4 kappa_bound_holds combined_kappa_spec matrix_ring_property number_field_height_condition_holds_2
        matrix_absolute_value_estimate absolute_height_hypothesis_holds eq_of_coefficient_map_eq number_field_submodule_condition_holds
            number_field_submodule_bound_1 explicit_prime_polynomial_bound
    kappa_integrality

theorem computable_height_constant : uniform_linear_form_condition :=
  ⟨fun p => complexity_dimension_max p.1 p.2.1 p.2.2.1 p.2.2.2, computable_four_argument_bound, number_field_independence_bound_1⟩

theorem computable_dimension_bound : exists_computable_independence_bound_1 :=
  ⟨fun p => kappa39_1 arithmetic_complexity_bound_1 kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1)
      kappa36_1 p.1 p.2.1 p.2.2, computable_kappa_triple, composite_bound_spec⟩

theorem computable_independence_constant : arithmetic_independence_condition :=
  ⟨fun p => kappa40_1 (kappa39_1 arithmetic_complexity_bound_1 kappa34_1 (kappa33_1 kappa32_1) (kappa35_1
      kappa34_1)
      kappa36_1) p.1 p.2.1 p.2.2,
    add_residue_representatives (computable_ternary_comp (C := kappa39_1 arithmetic_complexity_bound_1 kappa34_1 (kappa33_1 kappa32_1) (kappa35_1
        kappa34_1) kappa36_1) (computable_kappa_triple) Computable.fst
        (Computable.fst.comp Computable.snd)
        (coeff_mul_sub_extremes_mem (add_residue_representatives (Computable.snd.comp Computable.snd) (computable_const_nat 1)) (add_residue_representatives computable_fst_choose_two (computable_const_nat 1))))
      (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) Computable.fst) Computable.fst),
    kappa_independence_bound_spec⟩

set_option maxHeartbeats 2000000 in
theorem linear_independence_of_computable_bounds {C_c : ℕ → ℕ → ℕ} (hP : finite_family_bound_condition C_c) (hc : Computable fun p : ℕ × ℕ => C_c p.1
    p.2) :
    number_field_linear_independence := by
  have hA : Computable fun p : ℕ × ℕ × ℕ × ℕ => complexity_dimension_max p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1) :=
    computable_four_argument_comp (C := complexity_dimension_max) computable_four_argument_bound Computable.fst
      (Computable.fst.comp Computable.snd) (Computable.fst.comp (Computable.snd.comp
          Computable.snd))
      (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) (Computable.snd.comp (Computable.snd.comp Computable.snd))) (computable_const_nat 1))
  have hB : Computable fun p : ℕ × ℕ × ℕ × ℕ => 2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1 :=
    add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) (add_residue_representatives (Computable.snd.comp (Computable.snd.comp Computable.snd))
        (computable_const_nat 1)))
      (hc.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))) (computable_const_nat 1)
  have hM : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      max (complexity_dimension_max p.1 p.2.1 p.2.2.1 (2 * p.2.2.2 + 1)) (2 * (p.2.2.2 + 1) * C_c p.1 p.2.1 + 1)
          :=
    Primrec.nat_max.to_comp.comp hA hB
  have hM' : Computable fun p : ℕ × ℕ × ℕ × ℕ => composite_arithmetic_bound complexity_dimension_max C_c p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    hM.of_eq fun p => by unfold composite_arithmetic_bound; rfl
  exact ⟨_, hM', linear_independence_of_combined_bounds number_field_independence_bound_1 hP finite_set_field_bound finite_family_bound_holds
      fueter_polya_conjecture_holds_3⟩

theorem number_field_linear_independence_3 : number_field_linear_independence := linear_independence_of_computable_bounds ideal_family_estimate computable_ideal_bound_1

end

end ExplicitBounds_1.EffectiveSubspace_1
