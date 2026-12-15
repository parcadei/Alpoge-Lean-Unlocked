import P.LogDiscriminantLePrimeSum_M99795
import P.ScaledCorrectionsMemValuationSubringHo_M69510
import P.RationalBoxPolynomialCriterion_M87829
import P.ExistsSmallKernelVector_M38043
import P.ExistsBoxDivisorOfRationalSpan_M38099
import P.CurveCriticalLocusBound_M54989
import P.FiltrationPairingAddEqIntegral_M93031
import P.ExistsBalancedAffineRescaling_M49908
import P.MulVecEqZeroOfDetNeZero_M51784
import P.DeterminantProductEquationsOfCardAndPo_M63788
import P.DifferentialCriterionOfChordalBounds_M88708
import P.MapBilinearExpression_M08825
import P.HomogeneousSystemMono_M63946
import P.SpecializeRenameEqAevalMap_M83187
import P.FinitePrimeConditionOfMaxValuationDiff_M99569
import P.IntegralPolynomialHypothesisOfAuxCondi_M46609
import P.ExistsBinaryWeightReduction_M75714
import P.DifferentialControlOfIntegrality_M68049
import P.PrimePropertyOfChordalAndMinpoly_M67182
import P.FieldConditionOfMatrixValuation_M16965
import P.MaxEntryValuationLtInverseBound_M59020

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1.RationalBoxApproximation

theorem local_correction_hypotheses : LocalCorrectionHypotheses where
  p1 := P.scaled_corrections_mem_valuation_subring_holds
  p2 _ := P.binary_polynomial_of_tensor_lattice
  projection_eq_of_bracket_eq_zero := P.finite_place_chordal_distance_laws
  of_chordal_distance _ := P.rational_box_approximation_1
  number_field_condition_25 := P.rational_box_approximation_holds
  field_condition_of_chordal_distance _ _ := P.rational_box_approximation_2
  closed_pair_orbit_bound := P.embedding_of_discriminant_divisibility
  meromorphic_data _ := P.log_discriminant_le_prime_sum
  eip_100 := P.log_bound_of_discriminant_estimate
  x1 := X.exists_minor_bounded_coordinates
  deformed_anticommutator _ := X.log_product_ratio_matrix_bound
  cubic_parameter_bound := X.finite_sum_identity
  delta_le_initial_mul_pow_two _ := X.spanning_family_vanishing
  differential_criterion_of_chordal_bounds := differential_criterion_of_chordal_bounds
  field_condition_7 := C.box_absolute_value_bound
  field_condition_imp _ := C.box_field_condition
  finite_set_of_field_condition _ := C.box_finset_condition
  submodule_of_field_condition _ := C.box_submodule_condition
  c1 _ := C.exists_box_divisor_of_rational_span
  c2 _ _ _ := C.common_zeros_bound_of_not_dvd
  curve_point_vanishing_of_fiber_hypotheses _ _ := C.vanishing_of_many_curve_points
  integer_ring_criterion_of_saturation := C.exists_small_kernel_vector
  curve_point_bound_of_auxiliary_bounds _ _ _ _ := C.curve_point_bound_1
  valuation_extension_of_approximation _ := C.degree_bound_of_box_mem
  polynomial_reduction_of_finite_count _ := C.exists_small_irreducible_factors
  polynomial_criterion_of_valuation_bounds _ _ _ := C.curve_critical_locus_bound_2
  rational_representation_exists _ _ := C.rational_box_polynomial_criterion
  s1 := exists_bounded_homogeneous_matrix
  s2 := valuation_le_of_power_ratio_mem
  mul_vec_eq_zero_of_det_ne_zero := mul_vec_eq_zero_of_det_ne_zero
  determinant_product_equations_of_pos := determinant_product_equations_of_pos
  univariate_polynomial_condition_holds_1 := univariate_polynomial_condition_holds_1
  det_102 := det_102
  e1 := map_bilinear_expression
  e2 := e2
  spe_100 := spe_100
  finite_prime_condition_of_max_valuation_diff := finite_prime_condition_of_max_valuation_diff
  integral_polynomial_hypothesis_of_aux_conditions := integral_polynomial_hypothesis_of_aux_conditions
  eval_zero_combination_eq_sq := eval_zero_combination_eq_sq
  number_field_root_condition_holds_1 := number_field_root_condition_holds_1
  polynomial_height_condition_holds_10 := polynomial_height_condition_holds_10
  minpoly_of_scaled_corrections := minpoly_of_scaled_corrections
  finite_place_family_property := finite_place_family_property
  prime_property_of_chordal_and_minpoly := prime_property_of_chordal_and_minpoly
  differential_control_of_integrality := differential_control_of_integrality
  field_condition_of_matrix_valuation := field_condition_of_matrix_valuation
  number_field_polynomial_bound_holds_8 := number_field_polynomial_bound_holds_8
  key := addition_formula_derivatives

end NumberFieldPolynomials_1.RationalBoxApproximation
