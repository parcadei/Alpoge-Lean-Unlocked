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

lemma card_primitive_idempotent_data : card (PrimitiveIdempotentData x) = 2 * (x + 2) := by simp
lemma card_compatible_level_correspondences : card (CompatibleLevelCorrespondences x) = 3 * x + 7 := by simp; omega
lemma card_period_block_projection_le (h : 3 * x + 7 ≤ w) : card (period_block_projection x w) ≤ 2 * (x + 2) * w := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.zero_le (x * w)]
lemma card_monomial_circuit_le : card (HomogeneousMonomialCircuit x w) ≤ 2 * (x + 2) ^ 2 * w := by
  have := sum_le_card_nsmul (univ : Finset (Fin (x + 2))) (fun c => c.1 * w) ((x + 2) * w) fun c _ =>
    Nat.mul_le_mul_right _ c.2.le
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin, card_univ, smul_eq_mul] at *
  linarith
lemma card_bounded_lie_filtration_le (hN : card J ≤ N) : card (BoundedLieFiltration J x) ≤ 5 * (x + 2) * N := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul_left x hN, Nat.zero_le (x * N)]
lemma product_index_card_le (hN : card J ≤ N) : card (PrimitiveIdempotentData x × J × finite_index_bound_2 (x + 1)) ≤ 20 * (x + 2) ^ 2 * N := by
  have : card (finite_index_bound_2 (x + 1)) ≤ 10 * (x + 2) := by simp; omega
  rw [Fintype.card_prod, Fintype.card_prod J, card_primitive_idempotent_data]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hN this)).trans_eq (by ring)
lemma card_theta_pairs_le (hN : card J ≤ N) : card (theta_pair_condition J x) ≤ 100 * (x + 2) ^ 2 * N := by
  have := product_index_card_le (x := x) hN
  have : card (Option (arithmetic_compatibility_of_three_comparisons x) × J) ≤ 2 * (x + 2) ^ 2 * N := by
    rw [Fintype.card_prod]; exact Nat.mul_le_mul (by simp; nlinarith) hN
  rw [Fintype.card_sum]; linarith [Nat.zero_le ((x + 2) ^ 2 * N)]
lemma add_two_le_sq : x + 2 ≤ (x + 2) ^ 2 := Nat.le_self_pow two_ne_zero _

lemma card_lie_comparison_le (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) (h' : τ + C₁ + 2 ≤ w) :
    card (uniform_lie_comparison J x w) + card (binary_lie_comparison_property J (Fin (τ + C₁)) x w) ≤ 100 * (x + 2) ^ 2 * N * w := by
  have a1 := Nat.mul_le_mul hN (add_le_add ((card_period_block_projection_le h).trans (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 add_two_le_sq)))
    (card_monomial_circuit_le (x := x) (w := w)))
  have a2 := Nat.mul_le_mul ((card_bounded_lie_filtration_le (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 add_two_le_sq)))
    (show 1 ≤ w by omega)
  have a3 := Nat.mul_le_mul (product_index_card_le (x := x) hN)
    (show card ((Bool ⊕ Fin (τ + C₁)) ⊕ Fin w) ≤ 2 * w by simp; omega)
  rw [Fintype.card_prod, mul_assoc, ← Fintype.card_prod (J × _)] at a3
  rw [Fintype.card_sum, Fintype.card_sum (α := PrimitiveIdempotentData x × _), Fintype.card_prod J, Fintype.card_sum (α := period_block_projection x w),
    Fintype.card_prod Bool (BoundedLieFiltration J x), Fintype.card_prod (PrimitiveIdempotentData x), Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * w)]

lemma card_normalized_coordinates_le (hN : card J ≤ N) (hT : card PrimeAdicLiftingHypotheses ≤ τ) : card (NormalizedWeightCoordinates J PrimeAdicLiftingHypotheses x) ≤ 100 * (x + 2) ^ 2 * N * (τ + 1) := by
  have t : 1 ≤ τ + 1 := by omega
  have a1 := Nat.mul_le_mul hN (show card (Bool ⊕ PrimeAdicLiftingHypotheses) ≤ (x + 2) ^ 2 * (τ + 1) by
    have := Nat.mul_le_mul_right (τ + 1) (add_two_le_sq (x := x)); simp; nlinarith [Nat.zero_le (x * τ)])
  have a2 := Nat.mul_le_mul (Nat.mul_le_mul hN (show card (CompatibleLevelCorrespondences x) ≤ 4 * (x + 2) ^ 2 by
    have := add_two_le_sq (x := x); rw [card_compatible_level_correspondences]; omega)) t
  have a3 := Nat.mul_le_mul (product_index_card_le (x := x) hN) t
  have le_one_sub_inv_mul := Nat.mul_le_mul ((card_bounded_lie_filtration_le (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 add_two_le_sq))) t
  rw [Fintype.card_sum, Fintype.card_sum (α := J × _), Fintype.card_sum (α := PrimitiveIdempotentData x × _),
    Fintype.card_sum (α := Bool × _), Fintype.card_prod J, Fintype.card_prod J (CompatibleLevelCorrespondences x), Fintype.card_prod Bool,
    Fintype.card_bool]
  linarith [Nat.zero_le ((x + 2) ^ 2 * N * (τ + 1))]

lemma auxiliary_index_card_le (hN : card J ≤ N) (h : 3 * x + 7 ≤ w) : card (Bool × BoundedLieFiltration J x) + (card (Bool × BoundedLieFiltration J x) +
    (card J * (200 * (s + x * w + card (period_block_projection x w) + card (HomogeneousMonomialCircuit x w))) + card (PrimitiveIdempotentData x) * (C₁ * N * (s + w)))) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := add_two_le_sq (x := x)
  have a1 : s + x * w + card (period_block_projection x w) + card (HomogeneousMonomialCircuit x w) ≤ 5 * (x + 2) ^ 2 * (s + w) := by
    have := card_period_block_projection_le h; have := card_monomial_circuit_le (x := x) (w := w)
    nlinarith [Nat.mul_le_mul_right w q, Nat.mul_le_mul_right s q, Nat.zero_le (x * s)]
  have a2 := Nat.mul_le_mul ((card_bounded_lie_filtration_le (x := x) hN).trans (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 q)))
    (show 1 ≤ s + w by omega)
  rw [Fintype.card_prod Bool, Fintype.card_bool, card_primitive_idempotent_data]
  linarith [Nat.mul_le_mul hN a1, Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w)))]

lemma analytic_bound_of_coeff_vanishing (hN : card J ≤ N) : card J * (2 * s) + card (PrimitiveIdempotentData x) * (C₁ * N * (s + w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) ∧ card J * (2 * s) + card (PrimitiveIdempotentData x) * (N * ((x + 1) * w)) ≤
    2000 * (x + 2) ^ 2 * (C₁ + 1) * N * (s + w) := by
  have q := add_two_le_sq (x := x)
  have a1 := Nat.mul_le_mul hN (show 2 * s ≤ (x + 2) ^ 2 * (s + w) from Nat.mul_le_mul (by omega) (by omega))
  have a2 := Nat.mul_le_mul_left (2 * (x + 2) * N) (show (x + 1) * w ≤ (x + 2) * (s + w) from
    Nat.mul_le_mul (by omega) (by omega))
  rw [card_primitive_idempotent_data]
  constructor <;> linarith [Nat.mul_le_mul_right (C₁ * N * (s + w)) q, Nat.zero_le ((x + 2) ^ 2 * N * (s + w)),
    Nat.zero_le ((x + 2) ^ 2 * (C₁ * N * (s + w))), Nat.zero_le ((x + 2) * (C₁ * N * (s + w)))]

end
end Ari_102.PolynomialEliminationData.FiniteIncidence
