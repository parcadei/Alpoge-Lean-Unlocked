import P.BoundOfDisjointPrimeSupports_M05467
import P.PolynomialPropertyConstantFour_M72321
import P.PermutedCoordinateMatrix_M68816

namespace w_arith.NatBounds.CommonModulusApproximation_1

open w_arith.V.EffectiveForm_1 w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.RankOneRootRelations w_arith.AbelianHeights_1.PolynomialRelations_11 NumberFieldEmbeddings_1

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : Num_100 H)
include h

theorem polynomial_size_le_iterate (hx : x ≤ H^[n] b) :
    ArithmeticAnalysis.polynomial_size_majorant x ≤ H^[n + 12] b := by
  unfold ArithmeticAnalysis.polynomial_size_majorant
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
    | apply h.pow_le_span_bounded_monomials

theorem iterated_bound_for_arithmetic_complexity (hx : x ≤ H^[n] b) :
    ArithmeticAnalysis.model_bound x ≤ H^[n + 18] b := by
  unfold ArithmeticAnalysis.model_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply polynomial_size_le_iterate h
    | apply h.lev_100 | apply h.pow_le_span_bounded_monomials

theorem polynomial_height_le_iterate (hx : x ≤ H^[n] b) :
    ArithmeticAnalysis.cone_polynomial_height_bound x ≤ H^[n + 74] b := by
  unfold ArithmeticAnalysis.cone_polynomial_height_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply polynomial_size_le_iterate h
    | apply iterated_bound_for_arithmetic_complexity h | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials

theorem iterated_bound_for_polynomial_complexity (hx : x ≤ H^[n] b) :
    ArithmeticAnalysis.cone_polynomial_complexity_bound x ≤ H^[n + 97] b := by
  unfold ArithmeticAnalysis.cone_polynomial_complexity_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply iterated_bound_for_arithmetic_complexity h | apply polynomial_height_le_iterate h | apply h.lev_100
    | apply h.mat_101

theorem exponent_bound_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    ArithmeticAnalysis.exponent_bound_1 x y z u ≤ H^[n + 12] b := by
  unfold ArithmeticAnalysis.exponent_bound_1
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
    | apply h.pow_le_span_bounded_monomials

theorem permuted_matrix_le_iterate (hx : x ≤ H^[n] b) :
    permuted_coordinate_matrix x ≤ H^[n + 6] b := by
  unfold permuted_coordinate_matrix
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
    | apply height_lower_bound_matrix_log

theorem matrix_height_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    archimedean_matrix_height x y ≤ H^[n + 86] b := by
  unfold archimedean_matrix_height
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply permuted_matrix_le_iterate h | apply h.lev_100
    | apply h.mat_101 | apply h.pow_le_span_bounded_monomials | apply h.factorial_mul_exp_pow_le

theorem matrix_size_le_square (hx : x ≤ H^[n] b) :
    matrix_size_bound_3 x ≤ H^[n + 9] b := by
  unfold matrix_size_bound_3
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
    | apply height_lower_bound_matrix_log

theorem ternary_bound_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    level_bound_2 x y z ≤ H^[n + 210] b := by
  unfold level_bound_2
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply iterated_bound_for_polynomial_complexity h
    | apply exponent_bound_le_iterate h | apply matrix_height_le_iterate h | apply matrix_size_le_square h | apply h.mat_101 | apply h.pow_le_span_bounded_monomials

theorem matrix_dimension_le_iterate (hx : x ≤ H^[n] b) :
    matrix_dimension_bound_1 x ≤ H^[n + 8] b := by
  unfold matrix_dimension_bound_1
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
    | apply h.pow_le_span_bounded_monomials | apply h.factorial_mul_exp_pow_le

theorem core_bound_le_iterate (hx : x ≤ H^[n] b) :
    rank_bound_1 x ≤ H^[n + 44] b := by
  unfold rank_bound_1
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply matrix_dimension_le_iterate h
    | apply permuted_matrix_le_iterate h | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials | apply h.factorial_mul_exp_pow_le

theorem signed_level_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    signed_level_realization x y ≤ H^[n + 63] b := by
  unfold signed_level_realization
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply core_bound_le_iterate h
    | apply permuted_matrix_le_iterate h | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials | apply h.factorial_mul_exp_pow_le

theorem matrix_count_le_iterate (hx : x ≤ H^[n] b) :
    frame_dimension_bound x ≤ H^[n + 5] b := by
  unfold frame_dimension_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
    | apply height_lower_bound_matrix_log

theorem matrix_size_le_iterate (hx : x ≤ H^[n] b) :
    matrix_size_bound_5 x ≤ H^[n + 26] b := by
  unfold matrix_size_bound_5
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply matrix_count_le_iterate h | apply h.lev_100
    | apply h.mat_101 | apply h.pow_le_span_bounded_monomials | apply h.factorial_mul_exp_pow_le

theorem matrix_pair_bound_le_iterate_1 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    matrix_degree_bound x y ≤ H^[n + 43] b := by
  unfold matrix_degree_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply matrix_size_le_iterate h | apply h.lev_100
    | apply h.mat_101 | apply h.pow_le_span_bounded_monomials

theorem genus_matrix_size_le_iterate (hx : x ≤ H^[n] b) :
    genus_matrix_size x ≤ H^[n + 16] b := by
  unfold genus_matrix_size
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
    | apply h.pow_le_span_bounded_monomials

theorem dual_differentiation_le_iterate (hx : x ≤ H^[n] b) :
    dual_ideal_norm_bound x ≤ H^[n + 63] b := by
  unfold dual_ideal_norm_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply matrix_pair_bound_le_iterate_1 h
    | apply genus_matrix_size_le_iterate h | apply h.mat_101

theorem ideal_bound_le_iterate (hx : x ≤ H^[n] b) :
    ideal_index_bound x ≤ H^[n + 68] b := by
  unfold ideal_index_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply dual_differentiation_le_iterate h | apply h.lev_100
    | apply h.mat_101

theorem genus_bound_le_iterate (hx : x ≤ H^[n] b) :
    genus_bound_4 x ≤ H^[n + 202] b := by
  unfold genus_bound_4
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply ideal_bound_le_iterate h
    | apply dual_differentiation_le_iterate h | apply h.lev_100 | apply h.mat_101

theorem matrix_differential_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    matrix_differential_bound x y ≤ H^[n + 49] b := by
  unfold matrix_differential_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply genus_matrix_size_le_iterate h | apply h.lev_100
    | apply h.mat_101 | apply h.pow_le_span_bounded_monomials

theorem polynomial_pair_bound_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    bombieri_lang_height_bound_8 x y ≤ H^[n + 16] b := by
  unfold bombieri_lang_height_bound_8
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.mat_101 | apply h.pow_le_span_bounded_monomials
    | apply h.factorial_mul_exp_pow_le

theorem lattice_pair_comparison_le_iterate (hx : x ≤ H^[n] b) :
    lattice_pair_comparison x ≤ H^[n + 5] b := by
  unfold lattice_pair_comparison
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
    | apply height_lower_bound_matrix_log

theorem height_parameter_bound_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (wed_100 : v ≤ H^[n] b) :
    height_parameter_bound_1 x y z u v ≤ H^[n + 33] b := by
  unfold height_parameter_bound_1
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply polynomial_pair_bound_le_iterate h | apply lattice_pair_comparison_le_iterate h
    | apply h.mat_101 | apply h.pow_le_span_bounded_monomials

theorem polynomial_complexity_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (wed_100 : v ≤ H^[n] b) :
    height_parameter_bound x y z u v ≤ H^[n + 38] b := by
  unfold height_parameter_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply height_parameter_bound_le_iterate h | apply h.mat_101
    | apply functional_sub_le_of_replacement

theorem polynomial_parameter_bound_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (wed_100 : v ≤ H^[n] b) (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    lattice_pair_height_parameter_bound x y z u v w p ≤ H^[n + 152] b := by
  unfold lattice_pair_height_parameter_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply lattice_pair_comparison_le_iterate h
    | apply polynomial_complexity_le_iterate h | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials

theorem polynomial_aux_bound_le_iterate (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (wed_100 : v ≤ H^[n] b) (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    absolute_value_ackermann_bound x y z u v w p ≤ H^[n + 226] b := by
  unfold absolute_value_ackermann_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply height_parameter_bound_le_iterate h
    | apply polynomial_parameter_bound_le_iterate h | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials | apply functional_sub_le_of_replacement

theorem polynomial_complexity_le_iterate_1 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (wed_100 : v ≤ H^[n] b)
    (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    polynomial_complexity_bound_of_functions x y z u v w p ≤ H^[n + 326] b := by
  unfold polynomial_complexity_bound_of_functions
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply polynomial_complexity_le_iterate h
    | apply lattice_pair_comparison_le_iterate h | apply polynomial_aux_bound_le_iterate h | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials

theorem height_exponent_le_iterate_of_le_iterate (hx : x ≤ H^[n] b) :
    height_exponent x ≤ H^[n + 12] b := by
  unfold height_exponent
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply lattice_pair_comparison_le_iterate h | apply h.lev_100
    | apply h.mat_101

theorem polynomial_size_le_iterate_1 (hx : x ≤ H^[n] b) :
    genus_height_cutoff x ≤ H^[n + 41] b := by
  unfold genus_height_cutoff
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply lattice_pair_comparison_le_iterate h | apply height_exponent_le_iterate_of_le_iterate h
    | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials | apply h.factorial_mul_exp_pow_le

theorem polynomial_scale_le_iterate (hx : x ≤ H^[n] b) :
    bombieri_height_bound x ≤ H^[n + 31] b := by
  unfold bombieri_height_bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply lattice_pair_comparison_le_iterate h | apply height_exponent_le_iterate_of_le_iterate h
    | apply h.lev_100 | apply h.mat_101

theorem polynomial_factor_le_iterate (hx : x ≤ H^[n] b) :
    genus_degree_cutoff x ≤ H^[n + 16] b := by
  unfold genus_degree_cutoff
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply lattice_pair_comparison_le_iterate h | apply h.lev_100
    | apply h.mat_101 | apply h.pow_le_span_bounded_monomials | apply h.factorial_mul_exp_pow_le

theorem theta_parameter_le_iterate (hx : x ≤ H^[n] b) :
    bombieri_dimension_constant x ≤ H^[n + 12] b := by
  unfold bombieri_dimension_constant
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply lattice_pair_comparison_le_iterate h | apply h.lev_100
    | apply h.mat_101

theorem quadratic_growth_le_iterate {slope : ℕ → ℕ → ℕ} (h_le_7000 : iterated_growth_condition_1 H b 55 slope) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    quadratic_growth_sequence slope x y ≤ H^[n + 1656] b := by
  unfold quadratic_growth_sequence
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h_le_7000 | apply polynomial_complexity_le_iterate_1 h
    | apply height_exponent_le_iterate_of_le_iterate h | apply polynomial_size_le_iterate_1 h | apply polynomial_scale_le_iterate h | apply lattice_pair_comparison_le_iterate h | apply polynomial_factor_le_iterate h
    | apply theta_parameter_le_iterate h | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials | apply max_le

theorem slope_bound_le_iterate {slope : ℕ → ℕ → ℕ} (h_le_7000 : iterated_growth_condition_1 H b 52 slope) (hx : x ≤ H^[n] b) :
    height_slope_bound slope x ≤ H^[n + 4992] b := by
  unfold height_slope_bound
  refine bound_of_disjoint_prime_supports h 3322 ?_ fun _ _ => bound_of_disjoint_prime_supports h 1661 ?_ fun _ _ => ?_
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h_le_7000
    | apply quadratic_growth_le_iterate h | apply h.lev_100

end w_arith.NatBounds.CommonModulusApproximation_1
