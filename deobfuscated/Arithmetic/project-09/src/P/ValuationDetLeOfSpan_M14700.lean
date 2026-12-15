module

public import P.PreservedUnderNonnegShift_M17570

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section

namespace square_corner_polynomial_order_condition
variable {𝓛 : FiniteAdditiveEncoding} {N q s : ℕ}

def has_hilbert_growth (𝓛 : FiniteAdditiveEncoding) (N : ℕ) : Prop :=
  card 𝓛.fin_200 * (card 𝓛.iterated_ratio_closure + card 𝓛.EvenHeightInequalities) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.ArithmeticProjectorData + 𝓛.skew_adjoint_of_hermitian_contraction + 1) ≤ N

namespace has_hilbert_growth
variable (h : has_hilbert_growth 𝓛 N)
include h
lemma relation_generator_set : card (𝓛.fin_200 × 𝓛.EvenHeightInequalities) + card (AlgebraicCoordinateData 𝓛) ≤ N := by
  have e : card (AlgebraicCoordinateData 𝓛) = 2 ^ 𝓛.T * 𝓛.ArithmeticProjectorData := by simp
  rw [Fintype.card_prod, e]
  simp only [has_hilbert_growth, mul_add] at h
  omega
lemma extract_weighted_indices : card 𝓛.NormalizedWeightCoordinates + 1 ≤ 2 * N := by
  have e : card 𝓛.NormalizedWeightCoordinates = 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) + 2 * (2 ^ 𝓛.T * 𝓛.ArithmeticProjectorData) + 2 ^ 𝓛.T * 𝓛.skew_adjoint_of_hermitian_contraction := by simp; ring
  have := Nat.two_pow_pos 𝓛.T
  simp only [has_hilbert_growth, mul_add, mul_one] at h
  omega
lemma countable_tuples_with_range : card 𝓛.fin_200 * card 𝓛.iterated_ratio_closure ≤ N := by simp only [has_hilbert_growth, mul_add] at h; omega
lemma weighted_product_bound_2 : 2 ^ 𝓛.T ≤ N := by simp only [has_hilbert_growth, mul_add] at h; omega

variable {CompatibleLevelOperators : Type} [Fintype CompatibleLevelOperators]
lemma relation_plane_value (h3 : card CompatibleLevelOperators + 2 * 𝓛.T + 4 ≤ q) :
    card 𝓛.fin_200 * card (𝓛.iterated_ratio_closure ⊕ 𝓛.EvenHeightInequalities × ((Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses) ⊕ Option CompatibleLevelOperators ⊕ Unit)) ≤ N * q := by
  have a : card ((Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses) ⊕ Option CompatibleLevelOperators ⊕ Unit) ≤ q := by simp; omega
  have b : card 𝓛.fin_200 * (card 𝓛.iterated_ratio_closure + card 𝓛.EvenHeightInequalities) ≤ N := le_of_add_le_left h
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.EvenHeightInequalities]
  calc _ ≤ card 𝓛.fin_200 * (card 𝓛.iterated_ratio_closure * q + card 𝓛.EvenHeightInequalities * q) := by
        gcongr; exact Nat.le_mul_of_pos_right _ (by omega)
    _ = card 𝓛.fin_200 * (card 𝓛.iterated_ratio_closure + card 𝓛.EvenHeightInequalities) * q := by ring
    _ ≤ _ := by gcongr
lemma card_weight_indices_le (h3 : 2 * 𝓛.T + 1 ≤ q) : card ((𝓛.fin_200 × 𝓛.EvenHeightInequalities) × Option 𝓛.PrimeAdicLiftingHypotheses) ≤ N * q := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (le_of_add_le_left h.relation_generator_set) (by simp; omega)
lemma eli_100 (h3 : 𝓛.b + 1 ≤ q) : card (𝓛.NormalizedWeightCoordinates × Option (Fin 𝓛.b)) ≤ 2 * (N * q) := by
  rw [Fintype.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul (le_of_add_le_left h.extract_weighted_indices) (by simpa)
lemma exists_finsupp_finite_place_exponents (h3 : card CompatibleLevelOperators + 1 ≤ q) : card (Fin (card (AlgebraicCoordinateData 𝓛)) × Option CompatibleLevelOperators) ≤ N * q := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (le_of_add_le_right h.relation_generator_set) (by simpa)
lemma card_extended_indices_le (h3 : 𝓛.b + 2 * 𝓛.T + 1 ≤ q) :
    card (modular_matrix_space 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.complex_parameter_condition_1) × (𝓛.iterated_ratio_closure ⊕ 𝓛.EvenHeightInequalities × Option 𝓛.PrimeAdicLiftingHypotheses) ⊕
      (𝓛.integer_index ⊕ Fin 𝓛.ArithmeticProjectorData × Bool ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction) × Option (Fin 𝓛.b))) ≤ 5 * (N * q) := by
  have e : card (modular_matrix_space 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.complex_parameter_condition_1) × (𝓛.iterated_ratio_closure ⊕ 𝓛.EvenHeightInequalities × Option 𝓛.PrimeAdicLiftingHypotheses) ⊕
      (𝓛.integer_index ⊕ Fin 𝓛.ArithmeticProjectorData × Bool ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction) × Option (Fin 𝓛.b))) = card 𝓛.fin_200 * card 𝓛.iterated_ratio_closure +
      card ((𝓛.fin_200 × 𝓛.EvenHeightInequalities) × Option 𝓛.PrimeAdicLiftingHypotheses) + card (𝓛.NormalizedWeightCoordinates × Option (Fin 𝓛.b)) + 2 ^ 𝓛.T := by simp; ring
  have := h.countable_tuples_with_range
  have := h.weighted_product_bound_2
  have := h.card_weight_indices_le (q := q) (by omega)
  have := h.eli_100 (q := q) (by omega)
  have := Nat.le_mul_of_pos_right N (show 0 < q by omega)
  omega
lemma lie_word_functional_of_graph_condition (h3 : card CompatibleLevelOperators + 𝓛.b + 2 * 𝓛.T + 100 ≤ q) :
    card ((((𝓛.fin_200 × (𝓛.iterated_ratio_closure ⊕ 𝓛.EvenHeightInequalities × ((Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses) ⊕ Option CompatibleLevelOperators ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (AlgebraicCoordinateData 𝓛)) × Option CompatibleLevelOperators) ⊕
      (𝓛.fin_200 × 𝓛.EvenHeightInequalities) × Option 𝓛.PrimeAdicLiftingHypotheses) ⊕ 𝓛.NormalizedWeightCoordinates × Option (Fin 𝓛.b)) +
    (s + 16 * 2 ^ card Empty + 3 * N * q ^ 4 + 3 * N * q ^ 4 + 3 * N * q ^ 4 +
      card (modular_matrix_space 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.complex_parameter_condition_1) × (𝓛.iterated_ratio_closure ⊕ 𝓛.EvenHeightInequalities × Option 𝓛.PrimeAdicLiftingHypotheses) ⊕
        (𝓛.integer_index ⊕ Fin 𝓛.ArithmeticProjectorData × Bool ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction) × Option (Fin 𝓛.b)))) ≤ s + N * q ^ 100 := by
  have := h.relation_plane_value (CompatibleLevelOperators := CompatibleLevelOperators) (q := q) (by omega)
  have := h.card_weight_indices_le (q := q) (by omega)
  have := h.eli_100 (q := q) (by omega)
  have := h.exists_finsupp_finite_place_exponents (CompatibleLevelOperators := CompatibleLevelOperators) (q := q) (by omega)
  have := h.card_extended_indices_le (q := q) (by omega)
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h.weighted_product_bound_2
  have : 17 ≤ N * q := by nlinarith
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have : 11 * (N * q) + 9 * (N * q ^ 4) ≤ N * q ^ 100 := by
    have : N * q ≤ N * q ^ 1 := by simp
    nb
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_empty,
    Fintype.card_prod 𝓛.fin_200, mul_assoc 3]
  omega
end has_hilbert_growth

end square_corner_polynomial_order_condition
end
end Ari_102.PolynomialEliminationData
