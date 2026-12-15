import P.ReconstructionWeightLe_M87128

namespace w_arith.NatBounds.CommonModulusApproximation_1

open w_arith.V.EffectiveForm_1 w_arith.AbelianHeights_1

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : Num_100 H)
include h

theorem core_seventy_le_iterate (hx : x ≤ H^[n] b) :
    pairing_polynomial_degree_bound x ≤ H^[n + 16] b := by
  unfold pairing_polynomial_degree_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
    | apply h.pow_le_span_bounded_monomials

theorem core_three_le_iterate (hx : x ≤ H^[n] b) :
    twice_self_mul_succ x ≤ H^[n + 6] b := by
  unfold twice_self_mul_succ
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101

theorem unary_bound_le_eleven_more_iterates (hx : x ≤ H^[n] b) :
    packing_threshold x ≤ H^[n + 11] b := by
  unfold packing_threshold
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply core_three_le_iterate h
    | apply h.lev_100

theorem growth_le_eight_more_iterates (hx : x ≤ H^[n] b) :
    packing_bound x ≤ H^[n + 8] b := by
  unfold packing_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101

theorem growth_le_six_more_iterates (hx : x ≤ H^[n] b) :
    packing_count_2 x ≤ H^[n + 6] b := by
  unfold packing_count_2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101

theorem growth_le_nine_more_iterates (hx : x ≤ H^[n] b) :
    packing_height_bound x ≤ H^[n + 9] b := by
  unfold packing_height_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
    | apply h.pow_le_span_bounded_monomials

theorem aux_growth_le_eight_more_iterates (hx : x ≤ H^[n] b) :
    pairing_size_bound x ≤ H^[n + 8] b := by
  unfold pairing_size_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
    | apply h.pow_le_span_bounded_monomials

theorem growth_le_fourteen_more_iterates (hx : x ≤ H^[n] b) :
    cubic_pairing_size_bound x ≤ H^[n + 14] b := by
  unfold cubic_pairing_size_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply aux_growth_le_eight_more_iterates h
    | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials

theorem growth_le_twenty_five_more_iterates (hx : x ≤ H^[n] b) :
    pairing_polynomial_bound_2 x ≤ H^[n + 25] b := by
  unfold pairing_polynomial_bound_2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply growth_le_fourteen_more_iterates h
    | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials

theorem joint_growth_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (wed_100 : v ≤ H^[n] b)
    (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) (hq : q ≤ H^[n] b) (hr : r ≤ H^[n] b) (hs : s ≤ H^[n] b)
    (ht : t ≤ H^[n] b) :
    IntegralPolynomialHeights.arithmetic_complexity_sum x y z u v w p q r s t ≤ H^[n + 59] b := by
  unfold IntegralPolynomialHeights.arithmetic_complexity_sum
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101

theorem combine_iterate_bounds {FP : ℕ → ℕ} (h_loc_4848 : growth_condition_for_two_sequences H b 14 FP) {ComplexMatrixHypotheses : ℕ → ℕ} (h_le_6850 : growth_condition_for_two_sequences H b 11 ComplexMatrixHypotheses) {witt_lift_matrix_condition : ℕ → ℕ}
    (h_loc_17884 : growth_condition_for_two_sequences H b 9 witt_lift_matrix_condition) {ComplexMatrixIdentities : ℕ → ℕ} (local_measure_eq : growth_condition_for_two_sequences H b 12 ComplexMatrixIdentities) {BoundedIntegralSolution : ℕ → ℕ} (h_finite_24 : growth_condition_for_two_sequences H b 28 BoundedIntegralSolution)
    (hx : x ≤ H^[n] b) :
    IntegralPolynomialHeights.bound FP ComplexMatrixHypotheses witt_lift_matrix_condition ComplexMatrixIdentities BoundedIntegralSolution x ≤ H^[n + 146] b := by
  unfold IntegralPolynomialHeights.bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h_loc_4848 | apply h_le_6850 | apply h_loc_17884
    | apply local_measure_eq | apply h_finite_24 | apply joint_growth_le_iterate h | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials

theorem aux_growth_le_six_more_iterates (hx : x ≤ H^[n] b) :
    packing_search_bound x ≤ H^[n + 6] b := by
  unfold packing_search_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101

theorem aux_growth_le_fourteen_more_iterates (hx : x ≤ H^[n] b) :
    pairing_polynomial_bound_1 x ≤ H^[n + 14] b := by
  unfold pairing_polynomial_bound_1
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101

theorem combined_growth_le_forty_eight_more_iterates {F : ℕ → ℕ} (hF : growth_condition_for_two_sequences H b 9 F) {F' : ℕ → ℕ} (hF' : growth_condition_for_two_sequences H b 17 F')
    (hx : x ≤ H^[n] b) :
    combined_packing_bound F F' x ≤ H^[n + 48] b := by
  unfold combined_packing_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply hF | apply hF' | apply h.lev_100
    | apply h.mat_101

theorem unary_bound_le_six_more_iterates (hx : x ≤ H^[n] b) :
    succ_pow_twice_self x ≤ H^[n + 6] b := by
  unfold succ_pow_twice_self
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
    | apply h.pow_le_span_bounded_monomials

theorem growth_le_thirteen_more_iterates (hx : x ≤ H^[n] b) :
    packing_threshold_1 x ≤ H^[n + 13] b := by
  unfold packing_threshold_1
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply unary_bound_le_six_more_iterates h
    | apply h.lev_100 | apply h.mat_101

theorem binary_growth_le_fifteen_more_iterates (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    scaled_packing_bound x y ≤ H^[n + 15] b := by
  unfold scaled_packing_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101

theorem binary_growth_le_thirty_three_more_iterates (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    packing_size x y ≤ H^[n + 33] b := by
  unfold packing_size
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply growth_le_thirteen_more_iterates h | apply binary_growth_le_fifteen_more_iterates h | apply h.lev_100

theorem binary_growth_le_forty_one_more_iterates (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    packing_coefficient_bound_3 x y ≤ H^[n + 41] b := by
  unfold packing_coefficient_bound_3
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply binary_growth_le_thirty_three_more_iterates h
    | apply h.lev_100 | apply h.mat_101

theorem growth_le_seven_more_iterates (hx : x ≤ H^[n] b) :
    packing_polynomial_degree_bound x ≤ H^[n + 7] b := by
  unfold packing_polynomial_degree_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.mat_101 | apply h.pow_le_span_bounded_monomials
    | apply h.factorial_mul_exp_pow_le | apply functional_sub_le_of_replacement | apply height_lower_bound_matrix_log

theorem operation_le_six_more_iterates (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    packing_index_1 x y ≤ H^[n + 6] b := by
  unfold packing_index_1
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101

theorem core_sixty_one_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    residue_count_1 x y z ≤ H^[n + 13] b := by
  unfold residue_count_1
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply operation_le_six_more_iterates h
    | apply h.lev_100 | apply h.mat_101

theorem core_ninety_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    residue_bound_2 x y z ≤ H^[n + 19] b := by
  unfold residue_bound_2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply core_sixty_one_le_iterate h
    | apply h.lev_100 | apply h.mat_101

theorem core_fourteen_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    residue_threshold x y z ≤ H^[n + 30] b := by
  unfold residue_threshold
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply core_ninety_le_iterate h
    | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials

theorem core_eighty_six_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    scaled_residue_threshold_and_packing_index x y z ≤ H^[n + 43] b := by
  unfold scaled_residue_threshold_and_packing_index
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply core_fourteen_le_iterate h
    | apply operation_le_six_more_iterates h | apply h.lev_100 | apply h.mat_101

theorem four_variable_growth_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    packing_residue_bound x y z u ≤ H^[n + 87] b := by
  unfold packing_residue_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply core_eighty_six_le_iterate h
    | apply core_fourteen_le_iterate h | apply operation_le_six_more_iterates h | apply h.lev_100 | apply h.mat_101

theorem five_variable_growth_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (wed_100 : v ≤ H^[n] b) :
    packing_fiber_bound x y z u v ≤ H^[n + 178] b := by
  unfold packing_fiber_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply operation_le_six_more_iterates h
    | apply core_sixty_one_le_iterate h | apply core_ninety_le_iterate h | apply core_eighty_six_le_iterate h
    | apply four_variable_growth_le_iterate h | apply h.lev_100 | apply h.mat_101

theorem growth_le_twenty_four_more_iterates (hx : x ≤ H^[n] b) :
    packing_coefficient_bound_2 x ≤ H^[n + 24] b := by
  unfold packing_coefficient_bound_2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply core_three_le_iterate h
    | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials | apply h.factorial_mul_exp_pow_le | apply functional_sub_le_of_replacement | apply height_lower_bound_matrix_log

theorem aux_growth_le_seven_more_iterates (hx : x ≤ H^[n] b) :
    packing_polynomial_bound_2 x ≤ H^[n + 7] b := by
  unfold packing_polynomial_bound_2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101

theorem dedekind_bound_le_nine_more_iterates (hx : x ≤ H^[n] b) :
    modular_level_bound x ≤ H^[n + 9] b := by
  unfold modular_level_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
    | apply h.pow_le_span_bounded_monomials | apply h.factorial_mul_exp_pow_le

theorem dedekind_bound_le_forty_one_more_iterates (hx : x ≤ H^[n] b) :
    generator_bound x ≤ H^[n + 41] b := by
  unfold generator_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply dedekind_bound_le_nine_more_iterates h
    | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials

theorem functional_bound_le_twenty_seven_more_iterates {F : ℕ → ℕ} (hF : growth_condition_for_two_sequences H b 17 F) (hx : x ≤ H^[n] b) :
    nat_function_growth_bound F x ≤ H^[n + 27] b := by
  unfold nat_function_growth_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply hF | apply h.lev_100
    | apply h.mat_101

theorem pair_bound_le_twenty_nine_more_iterates (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    pairing_function (x, y) ≤ H^[n + 29] b := by
  unfold pairing_function
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101

theorem functional_bound_le_thirty_more_iterates {FC : ℕ → ℕ} (h_mem_2065 : growth_condition_for_two_sequences H b 17 FC) (hx : x ≤ H^[n] b) :
    packing_bound_transform FC x ≤ H^[n + 30] b := by
  unfold packing_bound_transform
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h_mem_2065 | apply h.lev_100
    | apply h.mat_101

theorem binary_bound_le_fifteen_more_iterates (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    packing_constant x y ≤ H^[n + 15] b := by
  unfold packing_constant
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101

theorem functional_growth_le_extended_iterate {F : ℕ → ℕ} (hF : growth_condition_for_two_sequences H b 281 F) (hx : x ≤ H^[n] b) :
    growth_cutoff_2 F x ≤ H^[n + 284] b := by
  unfold growth_cutoff_2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply hF | apply max_le

theorem composite_growth_control {h_loc_15689 : ℕ → ℕ} (h_loc_577 : growth_condition_for_two_sequences H b 19 h_loc_15689) {F₁ : ℕ → ℕ} (hF₁ : growth_condition_for_two_sequences H b 149 F₁)
    {F₂ : ℕ → ℕ} (hF₂ : growth_condition_for_two_sequences H b 51 F₂) {F₃ : ℕ → ℕ} (h_loc_4493 : growth_condition_for_two_sequences H b 58 F₃) {c₀ : ℕ → ℕ}
    (hc₀ : growth_condition_for_two_sequences H b 10 c₀) {F₄ : ℕ → ℕ} (h_loc_22578 : growth_condition_for_two_sequences H b 278 F₄) {h_arg_2362 : ℕ → ℕ} (h_arg_11530 : growth_condition_for_two_sequences H b 30 h_arg_2362)
    {h_arg_2120 : ℕ → ℕ} (h_arg_5175 : growth_condition_for_two_sequences H b 46 h_arg_2120) {h_arg_12715 : ℕ → ℕ → ℕ} (h_arg_5512 : iterated_growth_condition_1 H b 33 h_arg_12715) {h_arg_14296 : ℕ → ℕ → ℕ}
    (h_arg_8342 : iterated_growth_condition_1 H b 18 h_arg_14296) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    composite_parameter_bound_1 h_loc_15689 F₁ F₂ F₃ c₀ F₄ h_arg_2362 h_arg_2120 h_arg_12715 h_arg_14296 x y z ≤ H^[n + 1677] b := by
  unfold composite_parameter_bound_1
  dsimp only
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h_loc_577
    | apply hF₁ | apply hF₂ | apply h_loc_4493 | apply hc₀ | apply h_loc_22578 | apply h_arg_11530 | apply h_arg_5175 | apply h_arg_5512 | apply h_arg_8342
    | apply functional_growth_le_extended_iterate h | apply h.lev_100 | apply h.mat_101 | apply max_le

theorem primitive_recursive_bound_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    auxiliary_degree_bound_3 x y z u ≤ H^[n + 1680] b := by
  unfold auxiliary_degree_bound_3
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | apply composite_growth_control h
    | apply core_seventy_le_iterate h | apply combine_iterate_bounds h | apply unary_bound_le_eleven_more_iterates h
    | apply growth_le_eight_more_iterates h | apply growth_le_six_more_iterates h
    | apply growth_le_nine_more_iterates h | apply growth_le_twenty_five_more_iterates h
    | apply combined_growth_le_forty_eight_more_iterates h | apply aux_growth_le_six_more_iterates h
    | apply aux_growth_le_fourteen_more_iterates h | apply binary_growth_le_forty_one_more_iterates h | apply growth_le_seven_more_iterates h
    | apply five_variable_growth_le_iterate h | apply growth_le_twenty_four_more_iterates h | apply aux_growth_le_seven_more_iterates h
    | apply dedekind_bound_le_forty_one_more_iterates h | apply functional_bound_le_twenty_seven_more_iterates h | apply pair_bound_le_twenty_nine_more_iterates h
    | apply functional_bound_le_thirty_more_iterates h | apply binary_bound_le_fifteen_more_iterates h

theorem finite_family_growth_control {J₀ : ℕ → ℕ → ℕ} (hJ₀ : iterated_growth_condition_1 H b 1182 J₀) {F : ℕ → ℕ → ℕ → ℕ} (hF : uniform_finite_bounds H b 143 F)
    {a' : ℕ → ℕ → ℕ} (ha' : iterated_growth_condition_1 H b 39 a') {p₀ : ℕ → ℕ → ℕ} (hp₀ : iterated_growth_condition_1 H b 3 p₀) {a₁ : ℕ → ℕ}
    (ha₁ : growth_condition_for_two_sequences H b 5 a₁) {OrthogonalParitySystem : ℕ → ℕ → ℕ → ℕ → ℕ} (h_le_350 : uniform_combinatorial_bound H b 1683 OrthogonalParitySystem) {AuxiliaryHypotheses : ℕ → ℕ}
    (hFc : growth_condition_for_two_sequences H b 19 AuxiliaryHypotheses) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    auxiliary_growth_index J₀ F a' p₀ a₁ OrthogonalParitySystem AuxiliaryHypotheses x y z ≤ H^[n + 3107] b := by
  unfold auxiliary_growth_index
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply hJ₀ | apply hF | apply ha'
    | apply hp₀ | apply ha₁ | apply h_le_350 | apply hFc | apply h.lev_100 | apply h.mat_101

theorem primitive_recursive_iterate_bound {B : ℕ → ℕ} (hB : growth_condition_for_two_sequences H b 4 B) {G : ℕ → ℕ} (hG : growth_condition_for_two_sequences H b 4 G) {G₁ : ℕ → ℕ}
    (hG₁ : growth_condition_for_two_sequences H b 4 G₁) {G₂ : ℕ → ℕ} (hG₂ : growth_condition_for_two_sequences H b 4 G₂) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b)
    (hz : z ≤ H^[n] b) :
    recursive_majorant_1 B G G₁ G₂ x y z ≤ H^[n + 3110] b := by
  unfold recursive_majorant_1
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply hB
    | apply hG | apply hG₁ | apply hG₂ | apply finite_family_growth_control h | apply binary_recursive_bound_le_iterate h
    | apply polynomial_growth_le_iterate_1 h | apply binary_growth_le_thirty_six_more_iterates h | apply primitive_recursive_bound_le_iterate h
    | apply core_seventy_le_iterate h | apply h.lev_100 | apply h.mat_101

theorem polynomial_functional_bound_le_iterate {G : ℕ → ℕ} (hG : growth_condition_for_two_sequences H b 7 G) {F : ℕ → ℕ} (hF : growth_condition_for_two_sequences H b 8 F) {C : ℕ → ℕ → ℕ → ℕ}
    (hC : uniform_finite_bounds H b 3113 C) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    generation_degree_bound G F C x y z u ≤ H^[n + 3154] b := by
  unfold generation_degree_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply hG | apply hF | apply hC
    | apply h.lev_100 | apply h.mat_101

theorem matrix_bound_le_seven_more_iterates (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    number_field_matrix_comparison_bound x y ≤ H^[n + 7] b := by
  unfold number_field_matrix_comparison_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
    | apply functional_sub_le_of_replacement

theorem matrix_bound_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    matrix_comparison_degree_bound x y ≤ H^[n + 9] b := by
  unfold matrix_comparison_degree_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
    | apply functional_sub_le_of_replacement

theorem matrix_growth_le_iterate {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hC₁ : uniform_combinatorial_bound H b 218 C₁) {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h_arg_2312 : uniform_combinatorial_bound H b 3160 C₈) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    combined_degree_bound_1 C₁ C₈ x y z u ≤ H^[n + 3400] b := by
  unfold combined_degree_bound_1
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply hC₁ | apply h_arg_2312
    | apply matrix_bound_le_seven_more_iterates h | apply matrix_bound_le_iterate h | apply h.lev_100 | apply h.mat_101

theorem matrix_aux_growth_le_iterate {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hC₁ : uniform_combinatorial_bound H b 215 C₁) {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h_arg_2312 : uniform_combinatorial_bound H b 3157 C₈) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    composite_degree_bound_1 C₁ C₈ x y z u ≤ H^[n + 6803] b := by
  unfold composite_degree_bound_1
  split_ifs
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply hC₁
    | apply h_arg_2312 | apply matrix_growth_le_iterate h

theorem matrix_pair_bound_le_iterate {M₁ : ℕ → ℕ → ℕ} (hM₁ : iterated_growth_condition_1 H b 71 M₁) {M₂ : ℕ → ℕ} (hM₂ : growth_condition_for_two_sequences H b 6 M₂)
    {h_arg_6864 : ℕ → ℕ} (h_arg_3130 : growth_condition_for_two_sequences H b 208 h_arg_6864) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    matrix_complexity_bound M₁ M₂ h_arg_6864 x y ≤ H^[n + 299] b := by
  unfold matrix_complexity_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply hM₁ | apply hM₂ | apply h_arg_3130 | apply matrix_bound_le_iterate h | apply h.mat_101

theorem matrix_pair_aux_bound_le_iterate {M₁ : ℕ → ℕ → ℕ} (hM₁ : iterated_growth_condition_1 H b 68 M₁) {M₂ : ℕ → ℕ} (hM₂ : growth_condition_for_two_sequences H b 3 M₂) {h_arg_6864 : ℕ → ℕ}
    (h_arg_3130 : growth_condition_for_two_sequences H b 205 h_arg_6864) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    auxiliary_size_bound_2 M₁ M₂ h_arg_6864 x y ≤ H^[n + 601] b := by
  unfold auxiliary_size_bound_2
  split_ifs
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply hM₁
    | apply hM₂ | apply h_arg_3130 | apply matrix_pair_bound_le_iterate h

end w_arith.NatBounds.CommonModulusApproximation_1
