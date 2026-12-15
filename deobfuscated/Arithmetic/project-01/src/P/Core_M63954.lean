import P.Core_M94071

namespace NumberFieldEmbeddings_1.Closed_1

open IdealMatrices ArithmeticAnalysis LinearIndependenceBounds MatrixSubmodules_4

variable {H e : ℕ → ℕ} {C E : ℕ → ℕ → ℕ} {s x y z u v w i j k l m n : ℕ} [IterateUpperBound H s x i] [IterateUpperBound H s y j]
  [IterateUpperBound H s z k] [IterateUpperBound H s u l] [IterateUpperBound H s v m] [IterateUpperBound H s w n] [ArithmeticHypotheses H fun _ => e] [ArithmeticHypotheses H E] [WeightedLevelRepresentation H C]

instance : IterateUpperBound H s (differential_dimension_bound x) (i + 16) := .iterate_upper_bound_add x fun _ => by
  unfold differential_dimension_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (denominator_number_field_valuation_condition.height_error_term x) (i + 8) := .iterate_upper_bound_add x fun _ => by
  unfold denominator_number_field_valuation_condition.height_error_term
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (denominator_number_field_valuation_condition.polynomial_size_bound_of_two_parameters x) (i + 13) := .iterate_upper_bound_add x fun _ => by
  unfold denominator_number_field_valuation_condition.polynomial_size_bound_of_two_parameters
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (denominator_number_field_valuation_condition.weight_factor_condition x) (i + 6) := .iterate_upper_bound_add x fun _ => by
  unfold denominator_number_field_valuation_condition.weight_factor_condition
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (matrix_growth_bound_2 x) (i + 6) := .iterate_upper_bound_add x fun _ => by
  unfold matrix_growth_bound_2
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (matrix_norm_cutoff x) (i + 7) := .iterate_upper_bound_add x fun _ => by
  unfold matrix_norm_cutoff
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (matrix_norm_scale x) (i + 9) := .iterate_upper_bound_add x fun _ => by
  unfold matrix_norm_scale
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (factorial_square_matrix_bound x) (i + 14) := .iterate_upper_bound_add x fun _ => by
  unfold factorial_square_matrix_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (denominator_number_field_valuation_condition.extension_degree_bound_2 x) (i + 21) := .iterate_upper_bound_add x fun _ => by
  unfold denominator_number_field_valuation_condition.extension_degree_bound_2
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (denominator_number_field_valuation_condition.field_size_bound_1 x y z) (max i (max j k) + 42) := .lift₃ x y z fun _ => by
  unfold denominator_number_field_valuation_condition.field_size_bound_1
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (number_field_matrix_bound x y z) (max i (max j k) + 10) := .lift₃ x y z fun _ => by
  unfold number_field_matrix_bound
  rw [sum_integer_tuple_lengths]
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (denominator_number_field_valuation_condition.extension_degree_sum_bound x y z) (max i (max j k) + 66) := .lift₃ x y z fun _ => by
  unfold denominator_number_field_valuation_condition.extension_degree_sum_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (matrix_norm_scale_2 x) (i + 17) := .iterate_upper_bound_add x fun _ => by
  unfold matrix_norm_scale_2
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (denominator_number_field_valuation_condition.field_degree_threshold x) (i + 13) := .iterate_upper_bound_add x fun _ => by
  unfold denominator_number_field_valuation_condition.field_degree_threshold
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (denominator_number_field_valuation_condition.factorial_field_degree_bound x) (i + 33) := .iterate_upper_bound_add x fun _ => by
  unfold denominator_number_field_valuation_condition.factorial_field_degree_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (denominator_number_field_valuation_condition.field_degree_bound x) (i + 39) := .iterate_upper_bound_add x fun _ => by
  unfold denominator_number_field_valuation_condition.field_degree_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (growth_index_bound x) (i + 17) := .iterate_upper_bound_add x fun _ => by
  unfold growth_index_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (denominator_number_field_valuation_condition.field_degree_bound_4 x) (i + 21) := .iterate_upper_bound_add x fun _ => by
  unfold denominator_number_field_valuation_condition.field_degree_bound_4
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (denominator_number_field_valuation_condition.field_degree_bound_1 x y) (max i j + 65) := .lift₂ x y fun _ => by
  unfold denominator_number_field_valuation_condition.field_degree_bound_1
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (denominator_number_field_valuation_condition.tuple_height_weight x) (i + 9) := .iterate_upper_bound_add x fun _ => by
  unfold denominator_number_field_valuation_condition.tuple_height_weight
  rw [sum_integer_tuple_lengths]
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (NumberFieldEmbeddings_1.tuple_height_weight x) (i + 9) := .iterate_upper_bound_add x fun _ => by
  unfold NumberFieldEmbeddings_1.tuple_height_weight
  rw [sum_integer_tuple_lengths]
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (factorial_two_pow_mul_self x) (i + 5) := .iterate_upper_bound_add x fun _ => by
  unfold factorial_two_pow_mul_self
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (hom_family_extension_degree_bound x) (i + 14) := .iterate_upper_bound_add x fun _ => by
  unfold hom_family_extension_degree_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (denominator_number_field_valuation_condition.field_size_bound_3 x) (i + 25) := .iterate_upper_bound_add x fun _ => by
  unfold denominator_number_field_valuation_condition.field_size_bound_3
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (denominator_number_field_valuation_condition.field_size_bound x y z) (max i (max j k) + 132) := .lift₃ x y z fun _ => by
  unfold denominator_number_field_valuation_condition.field_size_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (matrix_size_bound_4 x) (i + 8) := .iterate_upper_bound_add x fun _ => by
  unfold matrix_size_bound_4
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (counting_tower_bound x y) (max i j + 18) := .lift₂ x y fun _ => by
  unfold counting_tower_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (trace_matrix_size_bound x) (i + 9) := .iterate_upper_bound_add x fun _ => by
  unfold trace_matrix_size_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (denominator_number_field_valuation_condition.field_complexity_bound x y z) (max i (max j k) + 49) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold denominator_number_field_valuation_condition.field_complexity_bound
  extract_lets Y'
  have : IterateUpperBound H t Y' _ := inferInstance
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (exponent_growth_bound e x) (i + 35) := .iterate_upper_bound_add x fun _ => by
  unfold exponent_growth_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (recursive_integrality_bound e C x) (i + 93) := .iterate_upper_bound_add x fun t => by
  intro _
  unfold recursive_integrality_bound composite_degree_bound
  extract_lets D'
  have : IterateUpperBound H t D' _ := inferInstance
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (ArithmeticLattices.exponent_threshold e C x y) (max i j + 275) := .lift₂ x y fun _ => by
  unfold ArithmeticLattices.exponent_threshold
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (submodule_bound_of_finite_ring_bounds x y) (max i j + 4) := .lift₂ x y fun _ => by
  unfold submodule_bound_of_finite_ring_bounds
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (finite_height_bound x y z u) (max i (max j (max k l)) + 21) := .iterate_upper_bound_of_four_bounds x y z u fun _ => by
  unfold finite_height_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (denominator_number_field_valuation_condition.uniformization_size_bound x y z u) (max i (max j (max k l)) + 53) := .iterate_upper_bound_of_four_bounds x y z u fun t => by
  intro _ _ _ _
  unfold denominator_number_field_valuation_condition.uniformization_size_bound
  extract_lets D' B'
  have : IterateUpperBound H t D' _ := inferInstance
  have : IterateUpperBound H t B' _ := inferInstance
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (field_count_bound x y) (max i j + 11) := .lift₂ x y fun _ => by
  unfold field_count_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (denominator_number_field_valuation_condition.field_degree_bound_2 x y z) (max i (max j k) + 151) := .lift₃ x y z fun _ => by
  unfold denominator_number_field_valuation_condition.field_degree_bound_2
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (denominator_number_field_valuation_condition.field_degree_bound_3 x y z) (max i (max j k) + 161) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold denominator_number_field_valuation_condition.field_degree_bound_3
  extract_lets k' B' D' H'
  have : IterateUpperBound H t k' _ := inferInstance
  have : IterateUpperBound H t B' _ := inferInstance
  have : IterateUpperBound H t D' _ := inferInstance
  have : IterateUpperBound H t H' _ := inferInstance
  exact .hei_100 inferInstance (by decide)

end NumberFieldEmbeddings_1.Closed_1
