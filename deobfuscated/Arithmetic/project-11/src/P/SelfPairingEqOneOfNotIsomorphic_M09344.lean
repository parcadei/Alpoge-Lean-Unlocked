import P.AuxiliaryMatrixEquations_M39043
import P.Kappa10_M79881

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1

def packing_poly_bound (N t : ℕ) : ℕ := 64 * N * (t + 1)
def packing_count (N q t : ℕ) : ℕ := packing_poly_bound N t ^ 2 * (2 * kappa6_1 N q) - 1
def lie_representation_prod (N q t : ℕ) : ℕ := 48 * N * (packing_count N q t + 1) * (t + 1)
def packing_degree_bound_1 (N q d t : ℕ) : ℕ := (4 * packing_count N q t + 4) * (packing_count N q t + 1) * (lie_representation_prod N q t + 1) + 8 * kappa11_1 N
    q d t + 5
def lie_derivation_defects (N q d t : ℕ) : ℕ := d * ((packing_count N q t + 1) * N * (kappa9_1 N q t + kappa8_1 N q) + 1)
def polynomial_family_index_bound (N q d t : ℕ) : ℕ := N * (kappa9_1 N q t + kappa8_1 N q) * packing_degree_bound_1 N q d t
def fueter_polya_count (N q t : ℕ) : ℕ := (lie_representation_prod N q t - packing_count N q t) * kappa9_1 N q t
def pairing_count (N q t : ℕ) : ℕ := kappa9_1 N q t * N * lie_representation_prod N q t
def packing_polynomial_dimension_bound (N q d t : ℕ) : ℕ := polynomial_dimension_bound_2 (packing_count N q t) (polynomial_family_index_bound N q d t)
def model_complexity_bound (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * packing_degree_bound_1 N q d t * (2 * kappa11_1 N q d t * lie_derivation_defects N q d t + 2 * kappa11_1 N q d t) + packing_degree_bound_1
      N q d t +
    2 * packing_polynomial_dimension_bound N q d t * N)
def recursive_packing_growth_bound (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * packing_polynomial_dimension_bound N q d t
  | j + 2 => recursive_packing_growth_bound N q d t u (j + 1) + packing_polynomial_dimension_bound N q d t +
      (d - 1) * (4 * (recursive_packing_growth_bound N q d t u (j + 1) + packing_polynomial_dimension_bound N q d t) + 2 + model_complexity_bound N q d t u)
def pairing_polynomial_bound (N q d t u j : ℕ) : ℕ := 4 * (recursive_packing_growth_bound N q d t u (j - 1) + packing_polynomial_dimension_bound N q d t) + 2 + model_complexity_bound N q d t u
def iterated_packing_bound (N q d t u : ℕ) : ℕ → ℕ
  | 0 => packing_degree_bound_1 N q d t
  | j + 1 => pairing_polynomial_bound N q d t u (j + 2)
def packing_scale (N q _t : ℕ) : ℕ := q * N
def packing_count_1 (N q t : ℕ) : ℕ := 8 * N * lie_representation_prod N q t * (t + 1)
def initial_kappa_bound (N q d t : ℕ) : ℕ :=
  4 * kappa11_1 N q d t * lie_derivation_defects N q d t + 4 * kappa11_1 N q d t + pairing_count N q t * packing_scale N q t * (8 * d * N + 8) +
      4 * N + 4
def self_pairing_eq_one_of_not_isomorphic (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + packing_count N q t + lie_representation_prod N q t + kappa11_1 N q d t + packing_degree_bound_1 N q d t + lie_derivation_defects N q d t + pairing_count N q t +
    polynomial_family_index_bound N q d t + packing_polynomial_dimension_bound N q d t + model_complexity_bound N q d t u + recursive_packing_growth_bound N q d t u (d + 1) + pairing_polynomial_bound N q d t u (d + 1) +
    initial_kappa_bound N q d t + packing_scale N q t + 10) ^ 8

def auxiliary_variable_weight_2 (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : auxiliary_variable_index_1 N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * kappa11_1 N q d t + 1 / (2 * lie_derivation_defects N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * kappa11_1 N q d t + c ρ i + 1 / (2 * lie_derivation_defects N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * kappa11_1 N q d t - (kappa9_1 N q t * ∑ i, c ρ i + N * kappa8_1 N q) + 1 / (2 * lie_derivation_defects N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * kappa11_1 N q d t : ℝ), (2 * kappa11_1 N q d t + 1 / (2 * lie_derivation_defects N q d t)) * lie_derivation_defects N q d t + 2 * kappa11_1
        N q d t,
      initial_kappa_bound N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, initial_kappa_bound N q d t, initial_kappa_bound N q d t] :
              Fin 8 → ℝ) k
  | _ => initial_kappa_bound N q d t

def recursive_packing_degree_estimate (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * kappa11_1 N q d t * lie_derivation_defects N q d t + kappa11_1 N q d t + 1) * packing_degree_bound_1 N q d t
  | j + 1 => d * (packing_degree_bound_1 N q d t * ((2 * kappa11_1 N q d t + 1 / (2 * lie_derivation_defects N q d t)) * lie_derivation_defects N q d t + 2 * kappa11_1 N
      q d t) +
      packing_polynomial_dimension_bound N q d t * N) + (1 + 1 / (4 * d)) * h' * recursive_packing_growth_bound N q d t u (j + 2)

theorem fueter_polya_count_le_pairing_count {N : ℕ} (q t : ℕ) (hN : 1 ≤ N) : fueter_polya_count N q t ≤ pairing_count N q t :=
  (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans <| (mul_comm _ _).trans_le <|
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hN)

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
