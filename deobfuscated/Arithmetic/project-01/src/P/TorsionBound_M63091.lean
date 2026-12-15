import P.ComputableFieldBoundOfComponents_M65116
import P.ExistsLipschitzRemainder_M72744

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
  (2 * 3 ^ galois_matrix_bound_1 g d n (cardinality_bound g N) (∑ m ∈ range (integral_degree_bound_of_estimates e n (alternating_expansion_bound n * d + 1)), C m 1) + 1) ^ n *
    (k * N * k) ^ (2 * g)

def pullback_blowup_step (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  let c := (logarithmic_error_term (G + x.1 + torsion_iteration_bound e (G + x.1))).factorial
  (x.1 * x.1 * c, x.2 * (index_count e C (G + x.1) + (c * x.1) ^ G * (c * x.1) ^ G + 1))

def torsionBound_1 (g d : ℕ) : ℕ :=
  let G := 8 * g * torsion_growth_bound (g + d)
  ((pullback_blowup_step e C G)^[G + 1] (1, 1)).2

def field_degree_condition_of_torsion_bound : Prop :=
  ∀ e C, NumberFieldPolynomials_2.degree_coefficient_bounds e C → ∀ g d, field_degree_condition_1 g d (torsionBound_1 e C g d)

end NumberFieldEmbeddings_1
