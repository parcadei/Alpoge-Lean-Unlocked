import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Field

namespace ExplicitBounds_1.ArithmeticBounds.IntegerIndex

open Encodable
variable {α : Type*} [Primcodable α]

def integer_coefficient_list (b : ℕ) : List ℤ := (List.range (2 * b + 1)).map fun n : ℕ => (n : ℤ) - (b : ℤ)

end ExplicitBounds_1.ArithmeticBounds.IntegerIndex

namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev paired_residue_indices (n : Type) (m : ℕ) : Type := (n → Fin m) × (n → Fin m)

end ExplicitBounds_1.ArithmeticLinearAlgebra

namespace ArithmeticAnalysis

open Complex Module

variable {σ : Type} [Fintype σ]

def polynomial_size_majorant (B : ℕ) : ℕ := (B + 1) * (B * (B ^ 2 * (B + 1) + 1) ^ B + 1)

def model_bound (B : ℕ) : ℕ := (polynomial_size_majorant B + 1) ^ (B + 1)

def cone_polynomial_height_bound (B : ℕ) : ℕ :=
  (2 * (B ^ 2 * polynomial_size_majorant B + 2) ^ (2 * B * polynomial_size_majorant B) *
    (model_bound B + 1)) ^ 3 ^ model_bound B

def cone_polynomial_complexity_bound (B : ℕ) : ℕ := model_bound B + cone_polynomial_height_bound B * B

end ArithmeticAnalysis

section
open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

def matrix_index_size (g : ℕ) : ℕ := 4 * 4 ^ g

def matrix_dimension (g : ℕ) : ℕ := (g + 3) * matrix_index_size g + 1

variable {g : ℕ}

def matrix_level_bound (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M)) ^ (2 * M ^ (2 * g))

def matrix_dimension_bound_3 (g : ℕ) : ℕ := matrix_dimension g * ((g + 1).factorial + 10 * (g + 2) ^ 3)

def iterated_degree_bound (g M R : ℕ) : ℕ :=
  ((g + 1).factorial * (M * (10 * R) ^ (g + 1)) ^ (g + 1)) ^ matrix_dimension g

def three_parameter_matrix_size_bound (g M R : ℕ) : ℕ :=
  matrix_level_bound g M + matrix_dimension_bound_3 g + 2 ^ matrix_dimension g * iterated_degree_bound g M R +
  M ^ 2 * (2 * g + 2) * R + M ^ (2 * g * (g + 2)) + (g + 1) ^ 2

end NumberFieldEmbeddings_1

end

section
open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex

variable {g : ℕ}

def matrix_dimension_bound_1 (g : ℕ) : ℕ := 2 ^ (g + 4) * (g + 2).factorial

end NumberFieldEmbeddings_1

end

namespace ExplicitBounds_1.ArithmeticLinearAlgebra

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {m : ℕ}

section
section
omit [Fintype n] [DecidableEq n]

def integer_series_to_laurent (b : paired_residue_indices n m) : (n → ℤ) × (n → ℤ) :=
  (fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ))

end

end

end ExplicitBounds_1.ArithmeticLinearAlgebra

namespace NumberFieldPolynomials_6

open Module Function Set

def con_101 (e : ℕ → ℕ) (n : ℕ) : ℕ := n + 1 + e n ^ (e n + 1) + e n * (2 * e n + 1) ^ (e n + 1) ^ n

def bound (e : ℕ → ℕ) (n : ℕ) : ℕ := (con_101 e)^[n + 1] n

end NumberFieldPolynomials_6

section
open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def period_matrix_size_bound (g : ℕ) : ℕ :=
  8 * (g + 1).factorial + 8 * g * ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ^ 2

end NumberFieldEmbeddings_1

end

section
open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Complex ArithmeticAnalysis

def tower_constants_binary_op (g N : ℕ) : ℕ :=
  (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) + N ^ (2 * g * (g + 1)) + g * N ^ 2 +
  4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) + N ^ 2 *
    (4 * g + 8) * period_matrix_size_bound g +
  N ^ (8 * (g + 1)) * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * period_matrix_size_bound g)) * 4 ^ g) ^ (g +
    1)) ^ 4

end NumberFieldEmbeddings_1

end

namespace ArithmeticAnalysis

def exponent_bound_1 (A k m e : ℕ) : ℕ := (48 ^ (A + 1) * (A + 1)) ^ ((k + m + 1) * e + 5)

end ArithmeticAnalysis

section
open ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Module

def polynomial_level_bound (g N : ℕ) : ℕ := (g + 1) * ((g + 1) * N ^ 2) ^ g

def genus_level_degree_bound (g N : ℕ) : ℕ :=
  N ^ g * N ^ g * ((g + 2) ^ polynomial_level_bound g N *
    ((g + 2) ^ polynomial_level_bound g N + polynomial_level_bound g N)) +
    polynomial_level_bound g N

end NumberFieldEmbeddings_1

end

section
open ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open NumberFieldPolynomials_6 Module Function Set

def projective_weight (k g N : ℕ) : ℕ := N ^ (2 * g) * (g + 2) ^ k

def weighted_product_bound_2 (k g N : ℕ) : ℕ := (projective_weight k g N + 1) * k + 2

def matrix_card_bound_1 (k g N : ℕ) : ℕ :=
  projective_weight k g N + weighted_product_bound_2 k g N * N ^ (2 * g) + weighted_product_bound_2 k g N + k + 1

def residue_degree_eq_finrank_of_surjective (e : ℕ → ℕ) (k g N : ℕ) : ℕ :=
  bound e (matrix_card_bound_1 k g N) + weighted_product_bound_2 k g N * N ^ (2 * g) * k + k

end NumberFieldEmbeddings_1

end

section
open ExplicitBounds_1.ArithmeticBounds
namespace ExplicitBounds_1.IdealMatrices

open Module Real Finset

def towerConst_1 (n : ℕ) : ℕ := ((n ^ n + 1) * (2 * (n ^ n) ^ 2) + n) * (n ^ n + 1)

end ExplicitBounds_1.IdealMatrices

end

section
open ExplicitBounds_1.ArithmeticBounds
namespace NumberFieldEmbeddings_1

open ArithmeticAnalysis

def sequence_bound_1 (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  matrix_dimension_bound_1 g * (residue_degree_eq_finrank_of_surjective e (genus_level_degree_bound g (matrix_dimension_bound_1 g)) g (matrix_dimension_bound_1 g)).factorial

def polynomial_complexity_bound_7 (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  NumberFieldPolynomials_6.bound e (matrix_card_bound_1 (genus_level_degree_bound g (matrix_dimension_bound_1 g)) g (matrix_dimension_bound_1 g))

def uniform_degree_bound_2 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g M d : ℕ) : ℕ :=
  polynomial_complexity_bound_7 e g * (cone_polynomial_complexity_bound (three_parameter_matrix_size_bound g M (4 * (g + 1).factorial)) + 1) * d +
    ∑ n ∈ Finset.range (polynomial_complexity_bound_7 e g), C n d

def degree_growth_bound_8 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := uniform_degree_bound_2 e C g (sequence_bound_1 e g) d

end NumberFieldEmbeddings_1

end

section
open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace ExplicitBounds_1.IdealMatrices

open Matrix Module

def number_field_degree_bound (n : ℕ) : ℕ :=
  ((2 * n ^ 2) ^ (2 * (8 * n))).factorial * (((8 * n) ^ (2 * n)).factorial * (n * (2 * n ^ 2))) + n

end ExplicitBounds_1.IdealMatrices

end

section
open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open ArithmeticAnalysis

def matrix_size_bound_7 (g M : ℕ) : ℕ :=
  (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + 2 * 12 ^ (4 * (g + 1).factorial * g) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) + (g + 2) ^ 2

end NumberFieldEmbeddings_1

end
