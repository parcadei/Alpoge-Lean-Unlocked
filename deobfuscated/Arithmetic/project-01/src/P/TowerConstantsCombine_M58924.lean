import P.TowerConstantsBinaryOp_M16846

namespace NumberFieldEmbeddings_1

open ArithmeticAnalysis

def genus_bound_3 (g : ℕ) : ℕ := 4 * matrix_dimension_bound_1 g

def tower_constants_combine (g M : ℕ) : ℕ := exponent_bound_1 (tower_constants_binary_op g M) 8 (4 * (g + 1)) (4 ^ g)

def level_parameter_bound (g M : ℕ) : ℕ := cone_polynomial_height_bound (tower_constants_combine g M) ^ (4 * M ^ 2) *
  (M ^ (8 * (g + 1))) ^ (polynomial_size_majorant (tower_constants_combine g M) * (4 * M ^ 2) * 4 ^ g)

def core_height_bound (g M : ℕ) : ℕ := (level_parameter_bound g M).factorial

end NumberFieldEmbeddings_1
