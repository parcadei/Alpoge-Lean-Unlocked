import P.Sized_M38132
import P.UniformSectionFrameBounds_M00167
import P.Core_M96112

namespace NumberFieldEmbeddings_1

open w_arith.AbelianHeights_1 ArithmeticAnalysis

def permuted_coordinate_matrix (g : ℕ) : ℕ := g * (g + 1) / 2 + 1

def rank_bound_1 (g : ℕ) : ℕ :=
  matrix_dimension_bound_1 g + 2 * (2 * permuted_coordinate_matrix g).factorial * ((permuted_coordinate_matrix g).factorial * (permuted_coordinate_matrix g * 2 ^ permuted_coordinate_matrix g))

def signed_level_realization (g e : ℕ) : ℕ := rank_bound_1 g + 512 * 4 ^ g * e * permuted_coordinate_matrix g * g ^ 2 * (g + 1).factorial

def archimedean_matrix_height (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + M ^ (2 * g * permuted_coordinate_matrix g) +
  4 * ((permuted_coordinate_matrix g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) + (permuted_coordinate_matrix g).factorial) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) +
  M ^ (8 * permuted_coordinate_matrix g) * ((permuted_coordinate_matrix g).factorial * (12 ^ (4 * (g + 1).factorial * g)) ^ permuted_coordinate_matrix g) ^ 4

def level_bound_2 (g M e : ℕ) : ℕ := cone_polynomial_complexity_bound (exponent_bound_1 (archimedean_matrix_height g M) (4 * matrix_size_bound_3 g) 0 (4 ^ g * e))

def dimension_size_bound (g N : ℕ) : ℕ := 2 * N ^ 2 * 4 ^ N ^ (2 * g)

def ran_100 (g M : ℕ) : ℕ :=
  dimension_size_bound g (M * ((g + 1) * ((g + 1) * M ^ 2) ^ g)) * (((g + 1) * M ^ 2) ^ g) ^ M ^ (2 * g)

end NumberFieldEmbeddings_1
