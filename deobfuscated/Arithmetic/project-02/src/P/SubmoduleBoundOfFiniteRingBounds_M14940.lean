import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.NumberTheory.NumberField.Basic
import P.ContDiffClmApplyOfContDiff_M27631

section
open ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open NumberField Matrix Module Polynomial Real

variable {g M H n : ℕ} {K : Type} [Field K] [NumberField K]

def integer_tuple_list (b k : ℕ) : List (List ℤ) :=
  (fun L => L.flatMap fun l => (IntegerIndex.integer_coefficient_list b).map (· :: l))^[k] [[]]

end NumberFieldEmbeddings_1

end

section
open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

def alternating_expansion_integral_degree_bound (d : ℕ) : ℕ := 2 * (d + 1) ^ 2 * (d + 1).factorial

def integral_degree_bound_7 (g k N : ℕ) : ℕ := ((2 * (N ^ 2 * k ^ 2) ^ 2 * k) ^ (2 * g)).factorial

def integral_degree_bound_of_estimates (e : ℕ → ℕ) (n r : ℕ) : ℕ := NumberFieldPolynomials_6.bound e (n * (n + 2) ^ n + r * n + r + n + 1)

def alternating_expansion_bound (n : ℕ) : ℕ := (n * (n + 2) ^ n + 1) * (n * ((n + 2) ^ n * ((n + 2) ^ n + n))) + 1

end NumberFieldEmbeddings_1

end

section
open ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Module

def galois_matrix_bound (g k N d : ℕ) : ℕ :=
  2 * d * (N ^ (2 * g)) ^ d + polynomial_level_bound g (2 * k * (d * N ^ 2)) + g

def galois_matrix_bound_2 (e : ℕ → ℕ) (N d n : ℕ) : ℕ :=
  (integral_degree_bound_of_estimates e n (alternating_expansion_bound n * d + 1) + n * n) * (d * N ^ 2)

def galois_matrix_bound_1 (g d n c s : ℕ) : ℕ :=
  d * ((alternating_expansion_bound n * d + 1) * (c + (g + 1) * (3 * d * alternating_expansion_integral_degree_bound d)) +
  alternating_expansion_bound n * ((4 ^ g + 1) * d + d * alternating_expansion_integral_degree_bound d + 1) + s) +
    ((4 ^ g + 1) * d + d * alternating_expansion_integral_degree_bound d)

end NumberFieldEmbeddings_1

end

namespace NumberFieldEmbeddings_1

open Finset ArithmeticAnalysis

def cardinality_bound (g N : ℕ) : ℕ := cone_polynomial_complexity_bound (exponent_bound_1 (tower_constants_binary_op g N) 8 (4 * (g + 1)) (4 ^ g))

def logarithmic_error_term (t : ℕ) : ℕ := polynomial_level_bound t (2 * (t * t)) ^ 2

def torsion_growth_bound (t : ℕ) : ℕ := (8 ^ (2 * t)).factorial * (t * 16)

variable (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ)

def torsion_iteration_bound (t : ℕ) : ℕ := 2 * (∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * matrix_dimension_bound_1 g
  let d := integral_degree_bound_7 g k N
  galois_matrix_bound_2 e N d (galois_matrix_bound g k N d)).factorial

def index_count (t : ℕ) : ℕ := ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * matrix_dimension_bound_1 g
  let d := integral_degree_bound_7 g k N
  let n := galois_matrix_bound g k N d
  (2 * 3 ^ galois_matrix_bound_1 g d n (cardinality_bound g N) (∑ m ∈ range (integral_degree_bound_of_estimates e n (alternating_expansion_bound n * d + 1)),
    C m 1) + 1) ^ n *
    (k * N * k) ^ (2 * g)

def pullback_blowup_step (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  let c := (logarithmic_error_term (G + x.1 + torsion_iteration_bound e (G + x.1))).factorial
  (x.1 * x.1 * c, x.2 * (index_count e C (G + x.1) + (c * x.1) ^ G * (c * x.1) ^ G + 1))

def torsionBound_1 (g d : ℕ) : ℕ :=
  let G := 8 * g * torsion_growth_bound (g + d)
  ((pullback_blowup_step e C G)^[G + 1] (1, 1)).2

end NumberFieldEmbeddings_1

section
open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

def differential_dimension_bound (g : ℕ) : ℕ := 2 * ((4 ^ g + 1) * genus_level_degree_bound g 2).factorial

end NumberFieldEmbeddings_1

end

section
open ExplicitBounds_1.ArithmeticBounds
namespace NumberFieldEmbeddings_1

open ArithmeticAnalysis

def exponent_growth_bound (e : ℕ → ℕ) (g : ℕ) : ℕ := sequence_bound_1 e g * differential_dimension_bound g

end NumberFieldEmbeddings_1

end

section
open ExplicitBounds_1 ExplicitBounds_1.ArithmeticLinearAlgebra ExplicitBounds_1.IdealMatrices
namespace NumberFieldEmbeddings_1

open Matrix Module NumberField

def matrix_size_bound_4 (n : ℕ) : ℕ :=
  (32 ^ (2 * (32 * n))).factorial * ((8 ^ (2 * n)).factorial * (n * 16)) + (32 * n + 2)

end NumberFieldEmbeddings_1

end

section
open ExplicitBounds_1
namespace NumberFieldEmbeddings_1

open NumberField IntermediateField Finset

def composite_degree_bound (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  let D := IdealMatrices.number_field_degree_bound (matrix_size_bound_4 b + ∑ g ∈ range (32 * b + 1), M g)
  D + ∑ g ∈ range (32 * b + 1), (M g ^ g * M g ^ g * (M g ^ g * M g ^ g) + ∑ d ∈ range (D + 1),
    C g d)

def recursive_integrality_bound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  composite_degree_bound (exponent_growth_bound e) fun g => uniform_degree_bound_2 e C g (exponent_growth_bound e g)

end NumberFieldEmbeddings_1

end

section
open ExplicitBounds_1 ExplicitBounds_1.ArithmeticLinearAlgebra ExplicitBounds_1.IdealMatrices
namespace NumberFieldEmbeddings_1

open NumberField Module Real

def number_field_degree_bound_5 (n : ℕ) : ℕ :=
  IdealMatrices.number_field_degree_bound n + IdealMatrices.towerConst_1 (IdealMatrices.number_field_degree_bound n)

end NumberFieldEmbeddings_1

end

namespace LinearIndependenceBounds

open RealInnerProductSpace Module Matrix

def matrix_growth_bound_2 (t : ℕ) : ℕ := (t.factorial * (t * t + 1) ^ t).factorial

def matrix_norm_cutoff (t : ℕ) : ℕ := (2 * t * (t + 2) ^ t + 1) ^ t

def matrix_norm_scale (t : ℕ) : ℕ := 2 * matrix_norm_cutoff t * (matrix_norm_cutoff t).factorial

def growth_index_bound (t : ℕ) : ℕ :=
  t.factorial * (matrix_norm_scale t * (t * (matrix_growth_bound_2 t * (matrix_norm_scale t * (t + 2) ^ t) *
    (t + 2) ^ t)) + 1) ^ t

end LinearIndependenceBounds

namespace LinearIndependenceBounds

open RealInnerProductSpace Module Matrix

variable {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
  {t c : ℕ}

def matrix_norm_scale_2 (t : ℕ) : ℕ := t.factorial *
  (matrix_norm_scale t * (t * (matrix_growth_bound_2 t * t * (matrix_norm_scale t * (t + 2) ^ t) *
    (t + 2) ^ t)) + 1) ^ t

end LinearIndependenceBounds

section
open ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Module NumberField

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {g M H : ℕ}
  {P : Matrix (Fin g) κ ℂ}

def number_field_matrix_bound (g M H : ℕ) : ℕ :=
  ((integer_tuple_list ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum ^
  (M ^ g * M ^ g * (M ^ g * M ^ g))

end NumberFieldEmbeddings_1

end

namespace NumberFieldEmbeddings_1

open Matrix LinearIndependenceBounds Polynomial

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {g h : ℕ}

def factorial_square_matrix_bound (t : ℕ) : ℕ :=
  t * t * (matrix_growth_bound_2 (t * t) * t.factorial * matrix_norm_scale (t * t)) ^ 2 + t

end NumberFieldEmbeddings_1

section
open ExplicitBounds_1 ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.IdealMatrices
namespace NumberFieldEmbeddings_1

open NumberField Module
open scoped IntermediateField

def factorial_two_pow_mul_self (n : ℕ) : ℕ := (2 ^ n).factorial * n

def hom_family_extension_degree_bound (n : ℕ) : ℕ := factorial_two_pow_mul_self n + (n.factorial ^ ((factorial_two_pow_mul_self n ^ factorial_two_pow_mul_self n + 1) *
  (2 * (factorial_two_pow_mul_self n ^ factorial_two_pow_mul_self n) ^ 2)) * 2 ^ factorial_two_pow_mul_self n + 2) ^ factorial_two_pow_mul_self n

end NumberFieldEmbeddings_1

end

section
open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

def submodule_bound_of_finite_ring_bounds (B B' : ℕ) : ℕ := B * (B * B + B' + 1)

end NumberFieldEmbeddings_1

end

section
open ExplicitBounds_1
namespace NumberFieldEmbeddings_1

open Module

def field_count_bound (b k : ℕ) : ℕ := 16 * k * polynomial_level_bound b (16 * k) * k

def finite_height_bound (b n k B : ℕ) : ℕ :=
  (((16 * k) ^ (2 * b) * B + 1) ^ polynomial_level_bound b (16 * k)) ^ 2 *
    (submodule_bound_of_finite_ring_bounds B (polynomial_level_bound b (16 * k) * submodule_bound_of_finite_ring_bounds B B) + 1) * n +
      (16 * k) ^ (2 * b) * B + polynomial_level_bound b (16 * k) + submodule_bound_of_finite_ring_bounds B B * n + n

end NumberFieldEmbeddings_1

end

namespace MatrixSubmodules_4

open Matrix

variable {R : Type} [Ring R] [StarRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def trace_matrix_size_bound (N : ℕ) : ℕ := ((2 ^ 2 ^ (N + 1) + 1) ^ 2 * (N + 1)) ^ 2 ^ N ^ 2

end MatrixSubmodules_4

section
open ExplicitBounds_1 ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.ArithmeticLinearAlgebra ExplicitBounds_1.IdealMatrices
namespace NumberFieldEmbeddings_1

section
open Matrix Module NumberField

def counting_tower_bound (b n : ℕ) : ℕ :=
  matrix_size_bound_4 b + n + 3 ^ (IdealMatrices.towerConst_1 (matrix_size_bound_4 b) * (n * n.factorial + n + 1))

end

end NumberFieldEmbeddings_1

end

section
open ExplicitBounds_1
namespace NumberFieldEmbeddings_1.denominator_number_field_valuation_condition

open NumberField LinearIndependenceBounds MatrixSubmodules_4

def tuple_height_weight (H : ℕ) : ℕ :=
  ((integer_tuple_list ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum

def field_complexity_bound (b n E : ℕ) : ℕ :=
  let Y := IdealMatrices.towerConst_1 E * (counting_tower_bound b n * (counting_tower_bound b n).factorial + counting_tower_bound b n +
    1)
  trace_matrix_size_bound ((tuple_height_weight (3 ^ (E * (1 + Y) + E)) + 1) ^ E + 16 * b) + 3 ^ (E * (1 + Y) + E)

def field_degree_bound_4 (t : ℕ) : ℕ := (t * t).factorial * (t * t * (t * t) + 1) ^ (t * t) +
  (growth_index_bound (t * t)).factorial * (growth_index_bound (t * t)).factorial

def field_degree_threshold (t : ℕ) : ℕ :=
  t * t.factorial * t.factorial * t.factorial * matrix_norm_scale (t * t * (t * t)) +
    (t * t * (t * t) + t * t.factorial)

def factorial_field_degree_bound (t : ℕ) : ℕ := (matrix_norm_scale_2 (field_degree_threshold t)).factorial * t.factorial * t.factorial

def field_degree_bound (t : ℕ) : ℕ := factorial_field_degree_bound (t + (16 ^ t) ^ t * 16)

def field_degree_bound_1 (b S : ℕ) : ℕ := field_degree_bound (field_degree_bound_4 (S + 16 * b) + 2 * b)

def weight_factor_condition (t : ℕ) : ℕ := ((2 * t + 1) ^ t) ^ (t + 2)

def extension_degree_bound_2 (t : ℕ) : ℕ := weight_factor_condition (factorial_square_matrix_bound t) + t * t

def height_error_term (n : ℕ) : ℕ := n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n))

def three_pow_height_error_add_index (n : ℕ) : ℕ := 3 ^ (height_error_term (n + 8) + n)

def field_size_bound_1 (b S k : ℕ) : ℕ :=
  three_pow_height_error_add_index (number_field_degree_bound_5 (b + 8 + k.factorial) + S +
    (9 * b + (extension_degree_bound_2 (S + 16 * b + k)).factorial))

def uniformization_size_bound (b n S t : ℕ) : ℕ :=
  let D := (((16 * t) ^ 2) ^ (2 * b)).factorial * b + (16 * t) ^ 2
  let B := D + 3 ^ (IdealMatrices.towerConst_1 D * (n * n.factorial + n + 1)) + (IdealMatrices.number_field_degree_bound
    (b + t) +
    3 ^ (IdealMatrices.towerConst_1 (IdealMatrices.number_field_degree_bound (b + t)) * (n * n.factorial + n + 1))) +
      (field_size_bound_1 b S t + (b + b + 1 + t))
  B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + height_error_term B

def field_degree_bound_3 (b n S : ℕ) : ℕ :=
  let k := (field_degree_bound_1 b S).factorial
  let B := uniformization_size_bound b n S (field_count_bound b k)
  let D := finite_height_bound b n k B + n * B * (2 * field_count_bound b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def extension_degree_sum_bound (b S k : ℕ) : ℕ := ∑ g ∈ .range (b + 1),
  let Y := number_field_degree_bound_5 (b + 8 * differential_dimension_bound g + k.factorial) + field_size_bound_1 b S k +
    (g + g + 1 + 8 * differential_dimension_bound g)
  number_field_matrix_bound g (8 * differential_dimension_bound g) (3 ^ (height_error_term Y + Y)) * 2 ^ k.factorial ^ (g + g)

def field_size_bound_3 (n : ℕ) : ℕ := tuple_height_weight (hom_family_extension_degree_bound n) * n ^ tuple_height_weight (hom_family_extension_degree_bound n)

def field_size_bound (b n S : ℕ) : ℕ :=
  extension_degree_sum_bound b S (field_degree_bound_1 b S) * field_size_bound_3 (3 ^ (2 * b * (2 * b)) + n + 3)

end NumberFieldEmbeddings_1.denominator_number_field_valuation_condition

end

section
open ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.ArithmeticLinearAlgebra ExplicitBounds_1.IdealMatrices
namespace NumberFieldEmbeddings_1

open NumberField Module

variable {g M d m B : ℕ} {C : ℕ → ℕ}

def recursive_extension_bound_1 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  number_field_degree_bound_5 n + number_field_degree_bound_5 n * ((List.range (number_field_degree_bound_5 n + 1)).map
    (degree_growth_bound_8 e C g)).sum

def triple_growth_bound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  recursive_extension_bound_1 e C (8 * x.1) (x.1 + sequence_bound_1 e (8 * x.1) + x.2.1) +
    recursive_extension_bound_1 e C x.1 (x.1 + sequence_bound_1 e x.1 + x.2.1 + x.2.2)

end NumberFieldEmbeddings_1

end

namespace WronskianLattices

open Matrix

variable {κ σ : Type} [Fintype κ] [DecidableEq κ]

def add_two_pow_twice (t : ℕ) : ℕ := (t + 2) ^ (2 * t)

def matrix_size_bound_2 (t ρ : ℕ) : ℕ := (t * (ρ + 1) * (2 * (2 * t * (ρ + 1) + 1) ^ t)) ^ 2

end WronskianLattices

section
open ExplicitBounds_1.ArithmeticBounds
namespace WronskianLattices

open Matrix

def matrix_square_times_sum_bound (t : ℕ) : ℕ := t * t * (t + add_two_pow_twice t)

def matrix_entry_bound (t : ℕ) : ℕ :=
  matrix_size_bound_2 t ((1 + t ^ 2 + (2 + matrix_size_bound_2 t (2 * t * (t + add_two_pow_twice t)))) *
    matrix_square_times_sum_bound t)

def matrix_index_bound_1 (t : ℕ) : ℕ := (t * matrix_entry_bound t + 1) ^ (2 * matrix_entry_bound t + 1) ^ (t * (t * t))

def matrix_size_bound_of_quadratic_index_term (t : ℕ) : ℕ :=
  matrix_size_bound_2 t (matrix_square_times_sum_bound t + t * t * (matrix_index_bound_1 t * matrix_index_bound_1 t * matrix_square_times_sum_bound t))

end WronskianLattices

end

namespace LinearIndependenceBounds

open RealInnerProductSpace Module

def order_bound (t : ℕ) : ℕ := WronskianLattices.matrix_size_bound_of_quadratic_index_term (t + (t * matrix_norm_scale t) ^ 2)

end LinearIndependenceBounds

section
open ExplicitBounds_1.ArithmeticBounds
namespace NumberFieldEmbeddings_1

open Matrix LinearIndependenceBounds RealInnerProductSpace

def bool_scalar (t : ℕ) : ℕ :=
  t * t + t * t + (t.factorial ^ 4 + t.factorial ^ 4 * matrix_norm_scale (t * t))

def order_bound_mul_parameter (t : ℕ) : ℕ := order_bound (bool_scalar t) * t

end NumberFieldEmbeddings_1

end

namespace NumberFieldEmbeddings_1

open Matrix

def modular_matrix_size (t : ℕ) : ℕ := order_bound_mul_parameter (t + ((16 ^ t) ^ t) ^ 2 * t.factorial)

end NumberFieldEmbeddings_1

section
open ExplicitBounds_1.ArithmeticBounds
namespace NumberFieldEmbeddings_1

open Matrix


def torus_approximation_matrix_bound (t : ℕ) : ℕ :=
  modular_matrix_size t + t.factorial * (t.factorial * modular_matrix_size t + 1) ^ t

end NumberFieldEmbeddings_1

end

namespace NumberFieldEmbeddings_1

variable {β D S : ℕ → ℕ}

namespace denominator_number_field_valuation_condition

def computable_parameter_bound_1 (b S k : ℕ) : ℕ := torus_approximation_matrix_bound (field_degree_bound_4 (S + 16 * b) + k + 2 * b)

end denominator_number_field_valuation_condition

end NumberFieldEmbeddings_1
