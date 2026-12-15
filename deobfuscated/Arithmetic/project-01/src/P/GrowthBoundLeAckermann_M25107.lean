import P.NormLeTwiceError_M60881
import P.SummableNormThetaTerms_M03612
import P.EffectiveFormBoundMono_M44041
import P.LeIterateOfLeOfLe_M24603
import P.TranslatedMatrixUpdateColumn_M37318
import P.ExistsProjectiveImagePolynomials_M50905
import P.PrimeFieldCondition_M26103
import P.IsUnitTwoOfOddChar_M92211
import P.RowDependenceOrExistsInvertibleMinor_M97972
import P.SumWeightedLinearCombination_M84032
import P.QuotientAeval_M22468
import P.IntegralPolynomialModel_M18201
import P.ExistsNonzeroMultihomogeneousEval_M89291
import P.AbsoluteValueIntCastLe_M38543
import P.PolynomialRelationConditionHolds_M81042
import P.AddTwoLeWindow_M69030
import P.Value_M82150
import P.IteratedBoundForPolynomialComplexity_M65011
import P.NormalizedGapBasisBound_M44830
import P.DirectionalValuationBoundOfTop_M29204
import P.ValuationComparison_M00748
import P.ExceptionalMono_M12961
import P.LiftedComplexityBoundOfPolynomialBound_M05978
import P.ExistsAuxiliaryConstant_M93780
import P.PolynomialHeightBoundHolds_M39497
import P.ThetaPolynomialValueEqTsum_M16906
import P.TotalDegreeAevalLeOfWeightedHomogeneou_M61550
import P.PrimeMatrixPropertyOfDerivationData_M38493
import P.ArithmeticPolynomialCriterion_M53683
import P.ReductionNumberFieldPolynomialConditio_M51074
import P.WeightedPolynomialBoundMono_M82396
import P.IntAevalMemValuationSubring_M37449
import P.SymmetricSpanNonsingular_M91361
import P.MapAevalInt_M40096
import P.AevalMinorPolynomial_M55747
import P.AevalMatrixDet_M05328
import P.NumberFieldValuationLe_M29663
import P.LocalRelationLe_M95227
import P.PrimePowerWindowAuxBounds_M85621
import P.RootEqZeroOrMem_M23581
import P.SkolemBoundHolds_M40099
import P.LocalValuationLe_M83423
import P.FourTupleEntries_M70243
import P.IterateWeightProfile_M62078
import P.EffectiveFormBoundMono_M39057
import P.ThetaGradientMatrixTransform_M13368
import P.PowLeIterateMaxSucc_M34612
import P.AevalDetMulEqSumUpdateRow_M75934

namespace w_arith.NatBounds.ArithmeticEstimates
open w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.GradedOperatorExpansion w_arith.V.EffectiveForm_1 w_arith.NatBounds.CommonModulusApproximation_1 w_arith.NatBounds.FiniteEnumeration_12 NumberFieldEmbeddings_1
open scoped Nat

theorem graded_operator_model_lifting_principles : GradedOperatorExpansion.ModelLiftingPrinciples where
  exists_bihomogeneous_coordinates := polynomial_presentation_property
  diagonal := finite_complex_matrix_condition
  invertible := symmetric_span_nonsingular
  volume := global_valuation_holds
  form := number_field_polynomial_estimate_holds
  number_field_abs_val := number_field_solution_le
  point := siegel_generator_from_lift
  chain := polynomial_relation_holds_8
  minor := local_relation_le
  exists_glued_residue_data := number_field_valuation_holds
  dedekind_extension_condition_holds_10 := derivative_remainder_dvd
  filtered_piece_le_homogeneous_image := valuation_growth_le
  projection := local_valuation_le
  levelZero := number_field_valuation_le
  sections := number_field_coordinate_bound_2
  kernel := cone_polynomial_property
  pow_dvd_of_mem_sup_span := valuation_comparison_12
  tangent_finrank_eq_trdeg_of_adjoin_eq_top := local_valuation_estimate_4
  step := iterate_weight_profile_1
  all := intermediate_field_condition_holds
  evaluation := prime_field_condition
  prime_matrix_property_of_derivation_data := prime_matrix_property_of_derivation_data
  exists_supported_symplectic_reduction := invertible_mod_prime
  shape := prime_matrix_condition_holds_1
  change := prime_rank_condition_1
  flat := prime_matrix_criterion_2
  rank := full_rank_mod_prime
  polynomial_data_8 := polynomial_relation_condition_holds_1
  roots := cone_indexed_coordinates_exist
  positivity := skolem_bound_holds
  local_section_differential := number_field_polynomial_criterion_24
  sized := arithmetic_polynomial_condition_21
  reduction_number_field_polynomial_condition := reduction_number_field_polynomial_condition
  fderiv_eq_quadratic_integral := composite_growth_le
  indexed_block_matrix := arithmetic_polynomial_criterion_10
  complex := integral_polynomial_model
  points := lifted_complexity_estimate_1
  top := polynomial_solution_exists

def period_matrix_auxiliary_degree_bound : ℕ → ℕ → ℕ := period_relation_auxiliary_degree period_degree_bound matrix_index_bound_2

theorem analytic_at_zero_of_series : theta_locus_degree_and_height_conditions period_matrix_auxiliary_degree_bound :=
  polynomial_coefficient_le polynomial_point_le lift_field_bound polynomial_point_condition_holds (theta_polynomial_height_bound polynomial_height_bound_holds theta_monomial_powerset_expansion)
    (polynomial_degree_le theta_monomial_powerset_expansion) _ _ (arithmetic_degree_of_height_bound polynomial_height_bound_holds) matrix_polynomial_degree_le

theorem growth_bound_le_ackermann (g n : ℕ) : period_matrix_auxiliary_degree_bound g n ≤ ack 6 (g + n + 5) := by
  have h := prime_power_window_ack (le_refl 4)
  rw [Nat.add_comm _ 5]
  refine (ackermann_iterate_absorption (c := 100) le_rfl ?_ (by omega)).trans (iterate_ack_le_succ 5 5 _)
  generalize (ack 4)^[5] = H at h
  have h₁ := arithmetic_degree_le_iterate h g n
  have h₂ := (matrix_degree_le_iterate h g).trans (h.iterate_le_size_add_mul le_rfl (Nat.le_add_right g n))
  have hg : g ≤ H^[0] (g + n) := Nat.le_add_right g n
  have hn : n ≤ H^[0] (g + n) := Nat.le_add_left n g
  unfold period_matrix_auxiliary_degree_bound period_relation_auxiliary_degree
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply matrix_dimension_le_iterate h | apply h.lev_100
    | apply h.mat_101 | apply h.pow_le_span_bounded_monomials | apply h.factorial_mul_exp_pow_le

theorem ackermann_parameter_bound : uniform_matrix_bound (derived_family_bound period_matrix_auxiliary_degree_bound) fun g n M d => ack 23 (g + n + M + d + 5) :=
  ackermann_matrix_bound graded_operator_model_lifting_principles analytic_at_zero_of_series

theorem ackermann_factorial_bound : uniform_matrix_bound (fun g n => (ack 9 (g + n + 5))!) fun g n M d => ack 23 (g + n + M + d + 5) :=
  fun g n => ⟨Nat.factorial_pos _, fun M hM hd => (ackermann_parameter_bound g n).2 M hM
    ((Nat.dvd_factorial (ackermann_parameter_bound g n).1 (arithmetic_bound_le_ack growth_bound_le_ackermann g n)).trans hd)⟩

end w_arith.NatBounds.ArithmeticEstimates
