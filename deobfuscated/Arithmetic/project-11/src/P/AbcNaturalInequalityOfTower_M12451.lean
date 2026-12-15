import P.LocalLogBounds_M67108
import P.AdmissibleScale_M54950
import P.ArithmeticComplexityBounds_M32193

namespace w_arith.PrimeSumEstimates
def log_count_bound (n m : ℕ) : ℕ := ((100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2)) ^ (E.PrimeResidueEstimates.residue_index n * 530)
end w_arith.PrimeSumEstimates

noncomputable section
namespace w_arith.PrimeSumEstimates
open E Ari_102 PrimeResidueEstimates

def finite_log_sum_condition : Prop := ∀ {A : DenseRationalPlaceSystem} (d : SubspaceDegree A), d.UniformBoxBounds 2000 → ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((ExplicitBounds_1.max_with_floor_ten 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (residue_index n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
  (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 → ∃ S : ExplicitBounds_1.PrimeCutoffData d n, ExplicitBounds_1.PrimeWindowBounds S (residue_index n) J t ∧
    ExplicitBounds_1.PrimeSumParameters_2 n (residue_index n) (residue_index n * 530) S.combined_degree_bound_4 J t ∧ S.sizes = 𝔖
def logarithmic_size_condition : Prop := ∀ (n : ℕ) (Q J : ℝ), 0 < n → 1 ≤ Q → (Q * 3 ^ (100 * n ^ 2)) ^ (residue_index n * 530) ≤ J →
  ∃ t : ℝ, Q ≤ t ∧ t ^ (residue_index n * 530) ≤ J ∧ 5 * (2 * Real.log J + 4) ^ n ≤ √t
def finite_set_log_bound : Prop := ∀ j : ℕ, 2 ≤ j → weighted_order_bound.height_error_term (prime_residue_bound_of_binary_bound log_count_bound) j ≤ AbcStatement_1.tower_1 2 (12 * j + 65)

def finite_log_sum_condition_1 : Prop := prime_residue_condition_10 → finite_log_sum_condition
def logarithmic_cardinality_condition : Prop := logarithmic_size_condition → finite_log_sum_condition → uniform_residue_bound log_count_bound
def finite_log_bound_of_estimate : Prop := weighted_order_bound.finite_log_bound → weighted_order_height_error_bound → finite_set_log_bound

theorem uniform_cardinality_estimate (span : MultivariatePolynomialCoefficients.bounded_period_expansion MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound) (coordinate_extensionality : prime_power_bound_condition prime_power_bound_1)
    (arithmetic_polynomial_holds : finite_log_bound_2) (loc : logarithmic_sum_bound) (exists_homogeneous_substitution : weighted_order_bound.finite_log_condition_1) {L : ℕ → ℕ → ℕ} (rule : uniform_residue_bound L) :
    weighted_order_bound.uniform_cardinality_bound DifferentialHypotheses (prime_residue_bound_of_binary_bound L) :=
  exists_homogeneous_substitution _ (loc span _ (arithmetic_polynomial_holds coordinate_extensionality L rule))

section
variable (inv_product_pos_and_le_inv_mul_pow : ∀ j, 2 ≤ j → weighted_order_bound.place_polynomial_bound_condition j (weighted_order_bound.height_error_term (prime_residue_bound_of_binary_bound log_count_bound) j)) (tower_1 : finite_set_log_bound)
include inv_product_pos_and_le_inv_mul_pow tower_1

theorem abc_natural_inequality_of_tower (nat : weighted_order_bound.natural_inequality_of_tower_bound) (n : ℕ) : AbcStatement_1.NaturalInequalityAt_1 (1 / (n + 1)) (AbcStatement_1.tower_1 3 (12 * n + 90) : ℕ) :=
  nat n _ (12 * (n + 2) + 65) (tower_1 _ (by omega)) (inv_product_pos_and_le_inv_mul_pow _ (by omega))

theorem log_bound_of_tower (h : weighted_order_bound.finite_log_condition_6) : weighted_order_bound.logarithmic_bound_condition (12 : ℕ) (78 : ℕ) :=
  h 12 65 (by norm_num) fun j hj => ⟨_, tower_1 j hj, inv_product_pos_and_le_inv_mul_pow j hj⟩
end

end w_arith.PrimeSumEstimates
