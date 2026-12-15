import P.ExistsValuationAdaptedCoordinates_M04555

namespace NumberFieldEmbeddings_1.Closed_1

open IdealMatrices ArithmeticAnalysis LinearIndependenceBounds MatrixSubmodules_4

variable {H e : ℕ → ℕ} {C E : ℕ → ℕ → ℕ} {s x y z u v w i j k l m n : ℕ} [IterateUpperBound H s x i] [IterateUpperBound H s y j]
  [IterateUpperBound H s z k] [IterateUpperBound H s u l] [IterateUpperBound H s v m] [IterateUpperBound H s w n] [ArithmeticHypotheses H fun _ => e] [ArithmeticHypotheses H E] [WeightedLevelRepresentation H C]

instance : IterateUpperBound H s (number_field_degree_bound x) (i + 8) := .iterate_upper_bound_add x fun _ => by
  unfold number_field_degree_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (towerConst_1 x) (i + 7) := .iterate_upper_bound_add x fun _ => by
  unfold towerConst_1
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (number_field_degree_bound_5 x) (i + 16) := .iterate_upper_bound_add x fun _ => by
  unfold number_field_degree_bound_5
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (projective_weight x y z) (max i (max j k) + 5) := .lift₃ x y z fun _ => by
  unfold projective_weight
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (weighted_product_bound_2 x y z) (max i (max j k) + 8) := .lift₃ x y z fun _ => by
  unfold weighted_product_bound_2
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (size x y z) (max i (max j k) + 13) := .lift₃ x y z fun _ => by
  unfold size
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (polynomial_level_bound x y) (max i j + 6) := .lift₂ x y fun _ => by
  unfold polynomial_level_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (genus_level_degree_bound x y) (max i j + 11) := .lift₂ x y fun _ => by
  unfold genus_level_degree_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (matrix_dimension_bound_1 x) (i + 5) := .iterate_upper_bound_add x fun _ => by
  unfold matrix_dimension_bound_1
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (polynomial_complexity_bound_7 e x) (i + 30) := .iterate_upper_bound_add x fun _ => by
  unfold polynomial_complexity_bound_7
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (polynomial_size_majorant x) (i + 9) := .iterate_upper_bound_add x fun _ => by
  unfold polynomial_size_majorant
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (model_bound x) (i + 11) := .iterate_upper_bound_add x fun _ => by
  unfold model_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (cone_polynomial_height_bound x) (i + 15) := .iterate_upper_bound_add x fun _ => by
  unfold cone_polynomial_height_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (cone_polynomial_complexity_bound x) (i + 17) := .iterate_upper_bound_add x fun _ => by
  unfold cone_polynomial_complexity_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (matrix_level_bound x y) (max i j + 6) := .lift₂ x y fun _ => by
  unfold matrix_level_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (matrix_index_size x) (i + 4) := .iterate_upper_bound_add x fun _ => by
  unfold matrix_index_size
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (matrix_dimension x) (i + 6) := .iterate_upper_bound_add x fun _ => by
  unfold matrix_dimension
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (matrix_dimension_bound_3 x) (i + 7) := .iterate_upper_bound_add x fun _ => by
  unfold matrix_dimension_bound_3
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (iterated_degree_bound x y z) (max i (max j k) + 8) := .lift₃ x y z fun _ => by
  unfold iterated_degree_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (three_parameter_matrix_size_bound x y z) (max i (max j k) + 13) := .lift₃ x y z fun _ => by
  unfold three_parameter_matrix_size_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (uniform_degree_bound_2 e C x y z) (max i (max j k) + 39) := .lift₃ x y z fun _ => by
  unfold uniform_degree_bound_2
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (residue_degree_eq_finrank_of_surjective e x y z) (max i (max j k) + 16) := .lift₃ x y z fun _ => by
  unfold residue_degree_eq_finrank_of_surjective
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (sequence_bound_1 e x) (i + 34) := .iterate_upper_bound_add x fun _ => by
  unfold sequence_bound_1
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (degree_growth_bound_8 e C x y) (max i j + 73) := .lift₂ x y fun _ => by
  unfold degree_growth_bound_8
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (recursive_extension_bound_1 e C x y) (max i j + 93) := .lift₂ x y fun _ => by
  unfold recursive_extension_bound_1
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (triple_growth_bound e C (x, y, z)) (max i (max j k) + 133) := .lift₃ x y z fun _ => by
  unfold triple_growth_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (torsion_growth_bound x) (i + 6) := .iterate_upper_bound_add x fun _ => by
  unfold torsion_growth_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (logarithmic_error_term x) (i + 10) := .iterate_upper_bound_add x fun _ => by
  unfold logarithmic_error_term
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (integral_degree_bound_7 x y z) (max i (max j k) + 9) := .lift₃ x y z fun _ => by
  unfold integral_degree_bound_7
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (integral_degree_bound_of_estimates e x y) (max i j + 10) := .lift₂ x y fun _ => by
  unfold integral_degree_bound_of_estimates
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (alternating_expansion_bound x) (i + 9) := .iterate_upper_bound_add x fun _ => by
  unfold alternating_expansion_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (galois_matrix_bound_2 e x y z) (max i (max j k) + 23) := .lift₃ x y z fun _ => by
  unfold galois_matrix_bound_2
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (galois_matrix_bound x y z u) (max i (max j (max k l)) + 13) := .iterate_upper_bound_of_four_bounds x y z u fun _ => by
  unfold galois_matrix_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (torsion_iteration_bound e x) (i + 58) := .iterate_upper_bound_add x fun _ => by
  unfold torsion_iteration_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (alternating_expansion_integral_degree_bound x) (i + 6) := .iterate_upper_bound_add x fun _ => by
  unfold alternating_expansion_integral_degree_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (galois_matrix_bound_1 x y z u v) (max i (max j (max k (max l m))) + 16) := .iterate_upper_bound_step x y z u v fun _ => by
  unfold galois_matrix_bound_1
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (exponent_bound_1 x y z u) (max i (max j (max k l)) + 6) := .iterate_upper_bound_of_four_bounds x y z u fun _ => by
  unfold exponent_bound_1
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (period_matrix_size_bound x) (i + 11) := .iterate_upper_bound_add x fun _ => by
  unfold period_matrix_size_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (tower_constants_binary_op x y) (max i j + 20) := .lift₂ x y fun _ => by
  unfold tower_constants_binary_op
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (cardinality_bound x y) (max i j + 43) := .lift₂ x y fun _ => by
  unfold cardinality_bound
  exact .hei_100 inferInstance (by decide)

instance : IterateUpperBound H s (index_count e C x) (i + 78) := .iterate_upper_bound_add x fun t => by
  unfold index_count
  exact .hei_100 (.pol_100 (b := fun _ => .pol_100 (b := fun _ => by
    extract_lets N d n
    have : IterateUpperBound H t d _ := inferInstance
    have : IterateUpperBound H t n _ := inferInstance
    infer_instance))) (by decide)

end NumberFieldEmbeddings_1.Closed_1
