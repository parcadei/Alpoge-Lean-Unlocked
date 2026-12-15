import P.AbcNaturalInequalityOfTower_M12451
import P.WeightFiltrationEstimate_M06764
import P.FinitePlaceWeightLowerBound_M70725
import P.ExistsIntegralMajorantFamily_M64022
import P.PairingDegreeBlockSize_M78569

namespace w_arith.PrimeSumEstimates
open witt_lift_polynomial_condition

def finite_family_bound (d t : ℕ) : ℕ := (17 + 3 * translated_modular_norm.height_degree_bound_3 d t ^ 2) * d
def int_matrix_family_bound (d t : ℕ) : ℕ := ExplicitBounds_1.ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds (directional_order 4 pow_four_half_size_sub_one degree_parameter d t)
def uniform_dimension_bound_1 (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  B (finite_family_bound d t) (d + 1) (pow_four_half_size_sub_one (translated_modular_norm.height_one_prime_weight 4 d t) + 1) (int_matrix_family_bound d t)
def finite_family_bound_of_bounds (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  translated_modular_norm.theta_conjugation_inverse_matrix ExplicitBounds_1.NumberFieldIdeals_2.combined_polynomial_bound_1 d t (uniform_dimension_bound_1 B d t) ((uniform_dimension_bound_1 B d t + 1) * int_matrix_family_bound d t)

def finite_cardinality_condition_3 : Prop := ∀ d t : ℕ, finite_family_bound_of_bounds (prime_residue_bound_of_binary_bound log_count_bound) d t ≤ AbcStatement_1.tower_1 2 (2500 * 2 ^ d * (t + 2))

theorem etale_solution_of_growth (hc : finite_family_growth_condition_1 4 pow_four_half_size_sub_one degree_parameter) {B : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : weighted_order_bound.uniform_cardinality_bound DifferentialHypotheses B)
    (d t : ℕ) : AbcStatement_1.EtaleSolution d (1 / (t + 1)) (finite_family_bound_of_bounds B d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact vanishing_of_opposite_linear_forms _ _
  refine translated_modular_norm.flat_bound_of_surjective_tests ExplicitBounds_1.NumberFieldIdeals_2.combined_polynomial_bound_1 ExplicitBounds_1.NumberFieldIdeals_2.combined_polynomial_field_bound ExplicitBounds_1.PolynomialDegree_4.prime_matrix_condition_of_aux 4 _ _ d t _ _ hd (hc (translated_modular_norm.height_one_prime_weight 4 d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := successors_le_common_bound 4 (translated_modular_norm.height_one_prime_weight 4 d t) (pow_four_half_size_sub_one (translated_modular_norm.height_one_prime_weight 4 d t)) (degree_parameter (translated_modular_norm.height_one_prime_weight 4 d t)) hd (two_le_height_degree_bound d t)
  have hcard : Fintype.card (translated_modular_norm.IntegralLieBracketBasis (translated_modular_norm.height_degree_bound_3 d t)) = 17 + 3 * translated_modular_norm.height_degree_bound_3 d t ^ 2 := by simp; ring
  have hmul : ∀ c : ℕ, c ≤ 17 → c * d ≤ finite_family_bound d t := fun c hc =>
    Nat.mul_le_mul_right d (le_trans hc (Nat.le_add_right 17 _))
  have one : 1 ≤ finite_family_bound d t := le_trans (by omega) (hmul 1 (by norm_num))
  unfold uniform_dimension_bound_1 int_matrix_family_bound directional_order
  generalize translated_modular_norm.pow_mul_unit_identity d (translated_modular_norm.height_degree_bound_3 d t) 4 (translated_modular_norm.height_one_prime_weight 4 d t) (pow_four_half_size_sub_one (translated_modular_norm.height_one_prime_weight 4 d t)) (degree_parameter (translated_modular_norm.height_one_prime_weight 4 d t)) = k at h1 h2 h3 h4 ⊢
  have hs := ExplicitBounds_1.ArithmeticCoefficients.pairing_degree_block_size.1 k
  have h_le_515 : k ≤ ExplicitBounds_1.ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k := le_trans (by nlinarith) hs
  have hle : finite_family_bound d t ≤ ExplicitBounds_1.ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k := by
    unfold finite_family_bound
    rw [← hcard]
    calc Fintype.card (translated_modular_norm.IntegralLieBracketBasis (translated_modular_norm.height_degree_bound_3 d t)) * d ≤ k * k := Nat.mul_le_mul h1 (by omega)
      _ = k ^ 2 := (sq k).symm
      _ ≤ ExplicitBounds_1.ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k := hs
  exact ExplicitBounds_1.ArithmeticCoefficients.pairing_degree_block_size.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ (finite_family_bound d t) (ExplicitBounds_1.ArithmeticCoefficients.scaled_sum_of_pairing_degree_bounds k)
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact le_rfl)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hmul 7 (by norm_num))
      (by rw [Fintype.card_unit]; exact one) one hle (Nat.succ_pos _) (h4.trans h_le_515) (h3.trans h_le_515))

end w_arith.PrimeSumEstimates
