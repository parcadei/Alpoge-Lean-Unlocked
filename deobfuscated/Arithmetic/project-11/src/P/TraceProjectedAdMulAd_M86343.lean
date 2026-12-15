import P.BlockMemLieAlgebraIff_M45749
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
def index_degree_bound (N t : ℕ) : ℕ := 8 * N * (t + 1) + 1
def matrix_size_bound (N q : ℕ) : ℕ := 2 * (Nat.log 2 (q * N) + 4)
def mem_iff_mul_vec_eq (N q t : ℕ) : ℕ := index_degree_bound N t ^ 2 * matrix_size_bound N q - 1
def pairing_degree_bound_1 (N q t : ℕ) : ℕ := index_degree_bound N t ^ 2 * matrix_size_bound N q - index_degree_bound N t * matrix_size_bound N q - 1
def coefficient_size_bound (N q t : ℕ) : ℕ := 3 * index_degree_bound N t * matrix_size_bound N q + 1
def auxiliary_parameter_bound (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (pairing_degree_bound_1 N q t + coefficient_size_bound N q t) + 1
def packing_polynomial_bound (N q d t : ℕ) : ℕ := 4 * mem_iff_mul_vec_eq N q t + 8 * auxiliary_parameter_bound N q d t + 5
def scaled_pairing_coeff_square_bound (N q d t : ℕ) : ℕ := d * (N * (pairing_degree_bound_1 N q t + coefficient_size_bound N q t) ^ 2 + 1)
def fueter_polya_degree_bound (N q d t : ℕ) : ℕ := N * (pairing_degree_bound_1 N q t + coefficient_size_bound N q t) * packing_polynomial_bound N q d t
def packing_parameter_bound_1 (N q t : ℕ) : ℕ := 16 * N * mem_iff_mul_vec_eq N q t * (t + 1)
def prime_weight_term (N q t : ℕ) : ℕ := (packing_parameter_bound_1 N q t - mem_iff_mul_vec_eq N q t) * pairing_degree_bound_1 N q t
def iterated_power_plus_linear_term (N q d t : ℕ) : ℕ := (2 * fueter_polya_degree_bound N q d t) ^ 4 ^ mem_iff_mul_vec_eq N q t + (mem_iff_mul_vec_eq N q t + 1) * fueter_polya_degree_bound N q d t
def final_degree_bound (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * packing_polynomial_bound N q d t * (2 * auxiliary_parameter_bound N q d t * scaled_pairing_coeff_square_bound N q d t + 2 * auxiliary_parameter_bound N q d t) + packing_polynomial_bound N q d t +
    2 * iterated_power_plus_linear_term N q d t * N)
def recursive_search_bound (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * iterated_power_plus_linear_term N q d t
  | j + 2 => recursive_search_bound N q d t u (j + 1) + iterated_power_plus_linear_term N q d t +
      (d - 1) * (4 * (recursive_search_bound N q d t u (j + 1) + iterated_power_plus_linear_term N q d t) + 2 + final_degree_bound N q d t u)
def packing_step_bound (N q d t u j : ℕ) : ℕ := 4 * (recursive_search_bound N q d t u (j - 1) + iterated_power_plus_linear_term N q d t) + 2 + final_degree_bound N q d t u
def packing_bound_sequence (N q d t u : ℕ) : ℕ → ℕ
  | 0 => packing_polynomial_bound N q d t
  | j + 1 => packing_step_bound N q d t u (j + 2)
def packing_initial_bound (N q d t : ℕ) : ℕ :=
  4 * auxiliary_parameter_bound N q d t * scaled_pairing_coeff_square_bound N q d t + prime_weight_term N q t * q * N + 4 * auxiliary_parameter_bound N q d t + 4 * N + 4
def trace_projected_ad_mul_ad (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + mem_iff_mul_vec_eq N q t + packing_parameter_bound_1 N q t + auxiliary_parameter_bound N q d t + packing_polynomial_bound N q d t + scaled_pairing_coeff_square_bound N q d t + prime_weight_term N q t + fueter_polya_degree_bound
      N q d t +
    iterated_power_plus_linear_term N q d t + final_degree_bound N q d t u + recursive_search_bound N q d t u (d + 1) + packing_step_bound N q d t u (d +
        1) + packing_initial_bound N q d t + 10) ^ 8

def auxiliary_variable_weight_1 (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : auxiliary_variable_index_1 N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * auxiliary_parameter_bound N q d t + 1 / (2 * scaled_pairing_coeff_square_bound N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * auxiliary_parameter_bound N q d t + c ρ i + 1 / (2 * scaled_pairing_coeff_square_bound N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * auxiliary_parameter_bound N q d t - (pairing_degree_bound_1 N q t * ∑ i, c ρ i + N * coefficient_size_bound N q t) + 1 / (2 * scaled_pairing_coeff_square_bound N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * auxiliary_parameter_bound N q d t : ℝ), (2 * auxiliary_parameter_bound N q d t + 1 / (2 * scaled_pairing_coeff_square_bound N q d t)) * scaled_pairing_coeff_square_bound N q d t + 2 * auxiliary_parameter_bound N q d
        t, packing_initial_bound N q d t,
      (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, packing_initial_bound N q d t, packing_initial_bound N q d t] : Fin 8 → ℝ) k
  | _ => packing_initial_bound N q d t

def auxiliary_weight_sequence (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * auxiliary_parameter_bound N q d t * scaled_pairing_coeff_square_bound N q d t + auxiliary_parameter_bound N q d t + 1) * packing_polynomial_bound N q d t
  | j + 1 => d * (packing_polynomial_bound N q d t * ((2 * auxiliary_parameter_bound N q d t + 1 / (2 * scaled_pairing_coeff_square_bound N q d t)) * scaled_pairing_coeff_square_bound N q d t + 2 * auxiliary_parameter_bound N q
      d t) +
      iterated_power_plus_linear_term N q d t * N) + (1 + 1 / (4 * d)) * h' * recursive_search_bound N q d t u (j + 2)

end ExplicitBounds_1.EffectiveSubspace_1
