import P.HomCongruenceOfTraceNondegenerate_M54382
import P.QuarticComplexityEstimate_M30395
import P.EffectiveFormBoundMono_M61476
import P.MulLePowAdd_M02075
import P.EffectiveFormBoundMono_M19670
import P.CoefficientComplexityLeTwiceHeight_M54587
import P.RenameMemWeightedSubspace_M73299
import P.TwiceAddTwoLePow_M39912
import P.MatrixMeasureMulLe_M22002
import P.NatAbsCoeffLeOfUnitTorusBound_M51844
import P.AddTwoLeMajorant_M00759
import P.PolynomialJetSpecializationBound_M99727
import P.IntegralPolynomialModelProperty_M81841
import P.EffectiveFormBoundMono_M94383
import P.PowLeGeneratorStep_M95024
import P.EffectiveFormBoundMono_M98650
import P.ArithmeticPolynomialIntegralMatrixWitn_M12849
import P.PowerGrowthLeOfGeneratorStep_M18412
import P.LeIterateOfLeOfLe_M75248
import P.NumberFieldPolynomialIntegralMatrixWit_M74552
import P.MulLePowAdd_M78514
import P.ExistsHomogeneousSubstitution_M63370
import P.ExistsRationalShiftDiagonal_M34384
import P.PolynomialSizeSumLe_M37245
import P.AddTwoLeMajorant_M06822
import P.UniformCardinalityBoundForPrimeResidue_M51623
import P.BlockSizeSpec_M62478
import P.NumberFieldPolynomialConditionHolds_M91911

namespace w_arith.V.CoprimeSumHypotheses
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.FiniteIndexData

theorem integral_matrix_estimates : IntegralMatrixEstimates :=
  ⟨IntegralMatrixEstimates.effective_coset_integral_matrix, IntegralMatrixEstimates.number_field_polynomial_integral_matrix_witness, IntegralMatrixEstimates.arithmetic_polynomial_integral_matrix_witness_1,
    IntegralMatrixEstimates.integral_matrix_witness_number_field_bound, IntegralMatrixEstimates.arithmetic_polynomial_integral_matrix_witness, IntegralMatrixEstimates.integral_polynomial_matrix_witness,
    IntegralMatrixEstimates.integral_arithmetic_map, IntegralMatrixEstimates.integral_matrix_witness_for_polynomial_condition, IntegralMatrixEstimates.integral_matrix_witness,
    IntegralMatrixEstimates.base_of_valuation_conditions, IntegralMatrixEstimates.integral_matrix_witness_number_field_polynomial, IntegralMatrixEstimates.integral_prime_matrix_witness⟩

theorem field_predicate_of_trace_bound (a : ℕ) : number_field_predicate_condition a (hom_congruence_of_trace_nondegenerate a 6) fun _ => True := by
  have up : ∀ i j, i < j → SiegelGeneratorStep a (hom_congruence_of_trace_nondegenerate a i) (hom_congruence_of_trace_nondegenerate a j) := fun _ _ h => siegel_generator_step_of_iterate_gap core_hypothesis_holds_1 h
  have leaf : ∀ {P}, IntegralMatrixWitness P → ∀ j, P (hom_congruence_of_trace_nondegenerate a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have scaled_span_pow_mul_mem : ∀ b Q, hom_congruence_of_trace_nondegenerate a 2 (b + Q) ≤ (Q + 2) ^ hom_congruence_of_trace_nondegenerate a 2 b := fun b Q => by
    have := iterated_number_field_polynomial_condition a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have s := integral_matrix_estimates
  have wi := number_field_polynomial_condition_holds_10 a _ _ (up 1 2 (by norm_num))
    (leaf (natural_number_bound PrimeSumEstimates.uniform_cardinality_bound_for_prime_residue_bound block_size_spec) 0)
  have st := coefficient_condition_of_siegel_step a _ _ (up 2 3 (by norm_num)) scaled_span_pow_mul_mem wi (leaf s.algebra 1) (leaf s.short 1)
    (leaf s.exi_118 1)
  have map_tensor_action_1 := prime_bound_of_siegel_step a _ _ (up 3 4 (by norm_num)) (leaf s.witt_bound_of_growth_duality 2) (leaf s.exi_118 2) st
  have bounded_relation_complexity_of_section_coordinate := polynomial_height_condition_holds_11 a _ _ (up 4 5 (by norm_num)) map_tensor_action_1 (leaf s.merge 3) (leaf s.presentation_relation 3)
    (leaf s.input 3) (leaf s.exi_118 3) (leaf s.height 3)
  have transformed_chart_value := arithmetic_polynomial_bound_holds a _ _ (up 0 1 (by norm_num))
  have de := number_field_condition_of_siegel_step a _ _ (up 2 5 (by norm_num))
    (arithmetic_coefficient_condition_of_bounds a _ _ (up 1 2 (by norm_num)) transformed_chart_value)
  exact arithmetic_polynomial_condition_holds_4 number_field_polynomial_condition_holds_20 a _ _ (up 5 6 (by norm_num)) (leaf s.weights 4) (leaf s.base 4) de bounded_relation_complexity_of_section_coordinate

theorem polynomial_property_of_trace_bound (clear : local_taylor_congruence.mv_polynomial_degree_condition_3) (elim : MultivariatePolynomialCoefficients.IntegralPolynomialTests) (a : ℕ) :
    number_field_relation_condition_2 a (hom_congruence_of_trace_nondegenerate a 3) :=
  natural_parameter_bound clear elim a _ _ (siegel_generator_step_of_iterate_gap (i := 0) core_hypothesis_holds_1)

end w_arith.V.CoprimeSumHypotheses
