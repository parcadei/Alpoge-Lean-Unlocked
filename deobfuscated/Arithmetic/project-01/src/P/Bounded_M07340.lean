import P.ThetaValueTable_M75688
import P.FieldBoundOfComputable_M76701
import P.RecursiveIntegralityBound_M37084

namespace NumberFieldEmbeddings_1.denominator_number_field_valuation_condition

open Eff_100 NumberField IdealMatrices LinearIndependenceBounds MatrixSubmodules_4 Height

def tuple_height_weight (H : ℕ) : ℕ := ((integer_tuple_list ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum

def field_complexity_bound (b n E : ℕ) : ℕ :=
  let Y := towerConst_1 E * (counting_tower_bound b n * (counting_tower_bound b n).factorial + counting_tower_bound b n + 1)
  trace_matrix_size_bound ((tuple_height_weight (3 ^ (E * (1 + Y) + E)) + 1) ^ E + 16 * b) + 3 ^ (E * (1 + Y) + E)

def field_degree_bound_4 (t : ℕ) : ℕ := (t * t).factorial * (t * t * (t * t) + 1) ^ (t * t) +
  (growth_index_bound (t * t)).factorial * (growth_index_bound (t * t)).factorial

def field_degree_threshold (t : ℕ) : ℕ :=
  t * t.factorial * t.factorial * t.factorial * matrix_norm_scale (t * t * (t * t)) + (t * t * (t * t) + t * t.factorial)

def factorial_field_degree_bound (t : ℕ) : ℕ := (matrix_norm_scale_2 (field_degree_threshold t)).factorial * t.factorial * t.factorial

def field_degree_bound (t : ℕ) : ℕ := factorial_field_degree_bound (t + (16 ^ t) ^ t * 16)

def field_degree_bound_1 (b S : ℕ) : ℕ := field_degree_bound (field_degree_bound_4 (S + 16 * b) + 2 * b)

def weight_factor_condition (t : ℕ) : ℕ := ((2 * t + 1) ^ t) ^ (t + 2)

def extension_degree_bound_2 (t : ℕ) : ℕ := weight_factor_condition (factorial_square_matrix_bound t) + t * t

def height_error_term (n : ℕ) : ℕ := n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n))

def polynomial_size_bound_of_two_parameters (n : ℕ) : ℕ := 3 ^ (height_error_term (n + 8) + n)

def field_size_bound_1 (b S k : ℕ) : ℕ :=
  polynomial_size_bound_of_two_parameters (number_field_degree_bound_5 (b + 8 + k.factorial) + S + (9 * b + (extension_degree_bound_2 (S + 16 * b + k)).factorial))

def uniformization_size_bound (b n S t : ℕ) : ℕ :=
  let D := (((16 * t) ^ 2) ^ (2 * b)).factorial * b + (16 * t) ^ 2
  let B := D + 3 ^ (towerConst_1 D * (n * n.factorial + n + 1)) + (number_field_degree_bound (b + t) +
    3 ^ (towerConst_1 (number_field_degree_bound (b + t)) * (n * n.factorial + n + 1))) + (field_size_bound_1 b S t + (b + b + 1 + t))
  B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + height_error_term B

def field_degree_bound_2 (b n S : ℕ) : ℕ := finite_height_bound b n (field_degree_bound_1 b S).factorial
  (uniformization_size_bound b n S (field_count_bound b (field_degree_bound_1 b S).factorial))

def field_degree_bound_3 (b n S : ℕ) : ℕ :=
  let k := (field_degree_bound_1 b S).factorial
  let B := uniformization_size_bound b n S (field_count_bound b k)
  let D := finite_height_bound b n k B + n * B * (2 * field_count_bound b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def extension_degree_sum_bound (b S k : ℕ) : ℕ := ∑ g ∈ .range (b + 1),
  let Y := number_field_degree_bound_5 (b + 8 * differential_dimension_bound g + k.factorial) + field_size_bound_1 b S k + (g + g + 1 + 8 * differential_dimension_bound g)
  number_field_matrix_bound g (8 * differential_dimension_bound g) (3 ^ (height_error_term Y + Y)) * 2 ^ k.factorial ^ (g + g)

def field_size_bound_3 (n : ℕ) : ℕ := tuple_height_weight (hom_family_extension_degree_bound n) * n ^ tuple_height_weight (hom_family_extension_degree_bound n)

def field_size_bound (b n S : ℕ) : ℕ :=
  extension_degree_sum_bound b S (field_degree_bound_1 b S) * field_size_bound_3 (3 ^ (2 * b * (2 * b)) + n + 3)

structure Bounded_1 (b n S : ℕ) : Prop where
  polarization_single_add_sub : uniformization_principle b n fun F => ∀ χ, equivariant_character_condition χ →
    ∃ P, IsPolarizationOfExponent F.complex P (field_degree_bound_1 b S).factorial ∧ ∀ s, integral_matrix_pair_condition (F.law s) (χ s) P P
  equations : ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K), Module.finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
    abelian_variety_bound b n A → abelian_variety_height_condition_2 (field_degree_bound_2 b n S) (logHeight₁ · ≤ field_degree_bound_2 b n S) A
  theta_table_of_lists : ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K), 2 ≤ n → Module.finrank ℚ K ≤ min b n →
    (discr K).natAbs ≤ n → abelian_variety_bound b n A →
      ∃ m, ∃ c : The_100 (dim A) (field_degree_bound_1 b S).factorial m,
        c.theta_value_entry_nonvanishing K n ∧ c.projective_point_field_condition (field_degree_bound_3 b n S) ∧ c.Isw_100 A
  classes : ∀ g ≤ b, uniform_field_bound g (min b n) n (field_size_bound b n S)

def number_field_integrality_condition_11 : Prop :=
  ∀ e C, NumberFieldPolynomials_2.degree_coefficient_bounds e C → ∀ b n E, recursive_integrality_bound e C b ≤ E → Bounded_1 b n (field_complexity_bound b n E)

end NumberFieldEmbeddings_1.denominator_number_field_valuation_condition
