module
public import P.NormalizedWeightCoordinates_M66759

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteIncidence
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w N τ C₁ s : ℕ} {J PrimeAdicLiftingHypotheses : Type} [Fintype J] [Fintype PrimeAdicLiftingHypotheses]

lemma card_primitive_idempotent_data : card (PrimitiveIdempotentData x) = 2 * (x + 2) := by
  simp [PrimitiveIdempotentData]
lemma card_compatible_level_correspondences : card (CompatibleLevelCorrespondences x) = 3 * x + 7 := by
  simp [CompatibleLevelCorrespondences, arithmetic_compatibility_of_three_comparisons, PrimitiveIdempotentData]; ring
lemma card_period_block_projection_le (h : 3 * x + 7 ≤ w) : card (period_block_projection x w) ≤ 2 * (x + 2) * w := by
  simp [period_block_projection, CompatibleLevelCorrespondences, arithmetic_compatibility_of_three_comparisons, PrimitiveIdempotentData]
  nlinarith
lemma card_monomial_circuit_le : card (HomogeneousMonomialCircuit x w) ≤ 2 * (x + 2) ^ 2 * w := by
  simp only [HomogeneousMonomialCircuit, BranchedFiberData, Fintype.card_prod, Fintype.card_sigma, Fintype.card_bool, Fintype.card_fin]
  have hs : ∑ c : Fin (x + 2), (c : ℕ) * w ≤ ∑ _c : Fin (x + 2), (x + 2) * w := by
    gcongr with c
    exact c.2.le
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  nlinarith
lemma card_bounded_lie_filtration_le (hN : card J ≤ N) : card (BoundedLieFiltration J x) ≤ 5 * (x + 2) * N := by
  simp [BoundedLieFiltration, PrimitiveIdempotentData]
  nlinarith [Nat.mul_le_mul_left (x + 2) hN]
lemma product_index_card_le (hN : card J ≤ N) : card (PrimitiveIdempotentData x × J × finite_index_bound_2 (x + 1)) ≤ 20 * (x + 2) ^ 2 * N := by
  simp [PrimitiveIdempotentData, finite_index_bound_2]
  nlinarith [Nat.mul_le_mul hN (show 4 * (x + 1) + 6 + 4 ≤ 10 * (x + 2) by omega), Nat.zero_le x]
lemma card_theta_pairs_le (hN : card J ≤ N) : card (theta_pair_condition J x) ≤ 100 * (x + 2) ^ 2 * N := by
  have e : card (theta_pair_condition J x) = (x + 4) * card J + card (PrimitiveIdempotentData x × J × finite_index_bound_2 (x + 1)) := by
    simp only [theta_pair_condition, arithmetic_compatibility_of_three_comparisons, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_bool,
      Fintype.card_fin]
    ring
  rw [e]
  have hj := product_index_card_le (x := x) hN
  have h1 : (x + 4) * card J ≤ 80 * (x + 2) ^ 2 * N :=
    Nat.mul_le_mul (show x + 4 ≤ 80 * (x + 2) ^ 2 by nlinarith) hN
  linarith
lemma add_two_le_sq : x + 2 ≤ (x + 2) ^ 2 := by
  nlinarith

lemma card_lie_comparison_le (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) (h' : τ + C₁ + 2 ≤ w) :
    card (uniform_lie_comparison J x w) + card (binary_lie_comparison_property J (Fin (τ + C₁)) x w) ≤ 100 * (x + 2) ^ 2 * N * w := by
  have hw : 1 ≤ w := by omega
  have e1 : card (uniform_lie_comparison J x w) = card J * (card (period_block_projection x w) + card (HomogeneousMonomialCircuit x w)) + 2 * card (BoundedLieFiltration J x) := by
    simp only [uniform_lie_comparison, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  have e2 : card (binary_lie_comparison_property J (Fin (τ + C₁)) x w) =
      card (PrimitiveIdempotentData x) * (card J * (4 * x + 14) * (τ + C₁ + w + 2)) + 2 * card (BoundedLieFiltration J x) := by
    simp only [binary_lie_comparison_property, weighted_index_family, finite_index_bound_2, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring
  rw [e1, e2, card_primitive_idempotent_data]
  have h_finite_128 := card_bounded_lie_filtration_le (x := x) hN
  have shifted_commutator_sandwich_eq_zero : card J * (card (period_block_projection x w) + card (HomogeneousMonomialCircuit x w)) ≤ N * (2 * (x + 2) * w + 2 * (x + 2) ^ 2 * w) :=
    Nat.mul_le_mul hN (Nat.add_le_add (card_period_block_projection_le h) card_monomial_circuit_le)
  have mul_106 : 2 * (x + 2) * (card J * (4 * x + 14) * (τ + C₁ + w + 2)) ≤
      2 * (x + 2) * (N * (10 * (x + 2)) * (2 * w)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hN (by omega)) (by omega))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (x + 2) * N * w ≤ (x + 2) ^ 2 * N * w := Nat.mul_le_mul_right w (Nat.mul_le_mul_right N add_two_le_sq)
  have scaled_product_le_scaled_sq : (x + 2) * N * 1 ≤ (x + 2) ^ 2 * N * w := Nat.mul_le_mul (Nat.mul_le_mul_right N add_two_le_sq) hw
  linarith

lemma card_normalized_coordinates_le (hN : card J ≤ N) (hT : card PrimeAdicLiftingHypotheses ≤ τ) : card (NormalizedWeightCoordinates J PrimeAdicLiftingHypotheses x) ≤ 100 * (x + 2) ^ 2 * N * (τ + 1) := by
  have e : card (NormalizedWeightCoordinates J PrimeAdicLiftingHypotheses x) = card J * (2 + card PrimeAdicLiftingHypotheses) + card J * card (CompatibleLevelCorrespondences x) +
      card (PrimitiveIdempotentData x × J × finite_index_bound_2 (x + 1)) + 2 * card (BoundedLieFiltration J x) + 2 * card (BoundedLieFiltration J x) := by
    simp only [NormalizedWeightCoordinates, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    ring
  rw [e, card_compatible_level_correspondences]
  have hj := product_index_card_le (x := x) hN
  have h_finite_128 := card_bounded_lie_filtration_le (x := x) hN
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have m1 : card J * (2 + card PrimeAdicLiftingHypotheses) ≤ N * (τ + 2) := Nat.mul_le_mul hN (by omega)
  have dot_product_singleton_words : card J * (3 * x + 7) ≤ N * (4 * (x + 2) ^ 2) :=
    Nat.mul_le_mul hN (by nlinarith)
  have ad_cube_apply_eq_ad_apply : N * τ ≤ (x + 2) ^ 2 * N * τ := Nat.mul_le_mul_right τ hP
  have number_field_polynomial_data_2 : (x + 2) * N ≤ (x + 2) ^ 2 * N := Nat.mul_le_mul_right N add_two_le_sq
  nlinarith

lemma auxiliary_index_card_le (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) : card (Bool × BoundedLieFiltration J x) + (card (Bool × BoundedLieFiltration J x) +
    (card J * (200 * (s + x * w + card (period_block_projection x w) + card (HomogeneousMonomialCircuit x w))) + card (PrimitiveIdempotentData x) * (C₁ * N * (s + w)))) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have hw : 1 ≤ s + w := by omega
  have hB : card (Bool × BoundedLieFiltration J x) ≤ 10 * (x + 2) * N := by
    rw [Fintype.card_prod, Fintype.card_bool]
    linarith [card_bounded_lie_filtration_le (x := x) hN]
  have hi : 200 * (s + x * w + card (period_block_projection x w) + card (HomogeneousMonomialCircuit x w)) ≤
      200 * (s + x * w + 2 * (x + 2) * w + 2 * (x + 2) ^ 2 * w) := by
    linarith [card_period_block_projection_le h, card_monomial_circuit_le (x := x) (w := w)]
  have eventually_eq_of_equal_invariants := Nat.mul_le_mul hN hi
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have hx : x ≤ (x + 2) ^ 2 := by nlinarith
  have derivation_coordinate_eq_sum : (x + 2) * N * 1 ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul (Nat.mul_le_mul_right N add_two_le_sq) hw
  have deriv_eq_sub_base_value : N * s ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul hP (Nat.le_add_right s w)
  have tensor_valuation_bound : x * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N hx) (Nat.le_add_left w s)
  have coordinate_ratio_bound : (x + 2) * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N add_two_le_sq) (Nat.le_add_left w s)
  have h_loc_22924 : (x + 2) ^ 2 * N * w ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul_left _ (Nat.le_add_left w s)
  have h_loc_21479 : (x + 2) * C₁ * N * (s + w) ≤ (x + 2) ^ 2 * C₁ * N * (s + w) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (Nat.mul_le_mul_right C₁ add_two_le_sq))
  have map_zeta_ratio_inv_action := Nat.zero_le ((x + 2) ^ 2 * N * (s + w))
  have determinant_product_equations_of_fintype := Nat.zero_le ((x + 2) ^ 2 * C₁ * N * (s + w))
  rw [card_primitive_idempotent_data]
  linarith

lemma analytic_bound_of_coeff_vanishing (hN : card J ≤ N) : card J * (2 * s) + card (PrimitiveIdempotentData x) * (C₁ * N * (s + w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) ∧ card J * (2 * s) + card (PrimitiveIdempotentData x) * (N * ((x + 1) * w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have hP : N ≤ (x + 2) ^ 2 * N := Nat.le_mul_of_pos_left N (by positivity)
  have eventually_eq_of_equal_invariants : card J * (2 * s) ≤ N * (2 * s) := Nat.mul_le_mul_right _ hN
  have deriv_eq_sub_base_value : N * s ≤ (x + 2) ^ 2 * N * (s + w) := Nat.mul_le_mul hP (Nat.le_add_right s w)
  have h_loc_21479 : (x + 2) * C₁ * N * (s + w) ≤ (x + 2) ^ 2 * C₁ * N * (s + w) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (Nat.mul_le_mul_right C₁ add_two_le_sq))
  have h_loc_14532 : (x + 2) * (x + 1) * N * w ≤ (x + 2) ^ 2 * N * (s + w) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N (by nlinarith)) (Nat.le_add_left w s)
  have map_zeta_ratio_inv_action := Nat.zero_le ((x + 2) ^ 2 * N * (s + w))
  have determinant_product_equations_of_fintype := Nat.zero_le ((x + 2) ^ 2 * C₁ * N * (s + w))
  rw [card_primitive_idempotent_data]
  constructor <;> linarith

end
end Ari_102.PolynomialEliminationData.FiniteIncidence
