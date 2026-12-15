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

private lemma valuation_det_le_of_span (n : ℕ) : card (modular_matrix_space n) = 2 ^ n := by
  simp [modular_matrix_space]

namespace has_hilbert_growth
variable (h : has_hilbert_growth 𝓛 N)
include h
lemma relation_generator_set : card (𝓛.fin_200 × 𝓛.EvenHeightInequalities) + card (AlgebraicCoordinateData 𝓛) ≤ N := by
  simp only [has_hilbert_growth, AlgebraicCoordinateData, FiniteAdditiveEncoding.fin_200, Fintype.card_prod, Fintype.card_fin, valuation_det_le_of_span, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma extract_weighted_indices : card 𝓛.NormalizedWeightCoordinates + 1 ≤ 2 * N := by
  simp only [has_hilbert_growth, FiniteAdditiveEncoding.fin_200, FiniteAdditiveEncoding.NormalizedWeightCoordinates, FiniteAdditiveEncoding.integer_index, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, valuation_det_le_of_span] at h ⊢
  ring_nf at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma countable_tuples_with_range : card 𝓛.fin_200 * card 𝓛.iterated_ratio_closure ≤ N := by
  simp only [has_hilbert_growth, FiniteAdditiveEncoding.fin_200, Fintype.card_prod, Fintype.card_fin, valuation_det_le_of_span, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega
lemma weighted_product_bound_2 : 2 ^ 𝓛.T ≤ N := by
  simp only [has_hilbert_growth, FiniteAdditiveEncoding.fin_200, Fintype.card_prod, Fintype.card_fin, valuation_det_le_of_span, mul_add, add_mul] at h ⊢
  have := Nat.one_le_two_pow (n := 𝓛.T)
  omega

variable {CompatibleLevelOperators : Type} [Fintype CompatibleLevelOperators]
lemma relation_plane_value (h3 : card CompatibleLevelOperators + 2 * 𝓛.T + 4 ≤ q) :
    card 𝓛.fin_200 * card (𝓛.iterated_ratio_closure ⊕ 𝓛.EvenHeightInequalities × ((Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses) ⊕ Option CompatibleLevelOperators ⊕ Unit)) ≤ N * q := by
  have hx : card (𝓛.iterated_ratio_closure ⊕ 𝓛.EvenHeightInequalities × ((Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses) ⊕ Option CompatibleLevelOperators ⊕ Unit)) ≤ (card 𝓛.iterated_ratio_closure + card 𝓛.EvenHeightInequalities) * q := by
    simp only [FiniteAdditiveEncoding.PrimeAdicLiftingHypotheses, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_option, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul_left (card 𝓛.EvenHeightInequalities) h3]
  have : card 𝓛.fin_200 * (card 𝓛.iterated_ratio_closure + card 𝓛.EvenHeightInequalities) ≤ N := le_trans (Nat.le_add_right _ _) h
  calc _ ≤ card 𝓛.fin_200 * ((card 𝓛.iterated_ratio_closure + card 𝓛.EvenHeightInequalities) * q) := Nat.mul_le_mul_left _ hx
    _ ≤ N * q := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ this
lemma card_weight_indices_le (h3 : 2 * 𝓛.T + 1 ≤ q) : card ((𝓛.fin_200 × 𝓛.EvenHeightInequalities) × Option 𝓛.PrimeAdicLiftingHypotheses) ≤ N * q := by
  rw [Fintype.card_prod (𝓛.fin_200 × 𝓛.EvenHeightInequalities) (Option 𝓛.PrimeAdicLiftingHypotheses), Fintype.card_option]
  have := relation_generator_set h
  calc card (𝓛.fin_200 × 𝓛.EvenHeightInequalities) * (card 𝓛.PrimeAdicLiftingHypotheses + 1) ≤ card (𝓛.fin_200 × 𝓛.EvenHeightInequalities) * q :=
        Nat.mul_le_mul_left _ (by simp only [FiniteAdditiveEncoding.PrimeAdicLiftingHypotheses, Fintype.card_sum, Fintype.card_fin]; omega)
    _ ≤ N * q := Nat.mul_le_mul_right _ (by omega)
lemma eli_100 (h3 : 𝓛.b + 1 ≤ q) : card (𝓛.NormalizedWeightCoordinates × Option (Fin 𝓛.b)) ≤ 2 * (N * q) := by
  rw [Fintype.card_prod 𝓛.NormalizedWeightCoordinates (Option (Fin 𝓛.b)), Fintype.card_option, Fintype.card_fin]
  have := extract_weighted_indices h
  calc card 𝓛.NormalizedWeightCoordinates * (𝓛.b + 1) ≤ card 𝓛.NormalizedWeightCoordinates * q := Nat.mul_le_mul_left _ h3
    _ ≤ (2 * N) * q := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (N * q) := by ring
lemma exists_finsupp_finite_place_exponents (h3 : card CompatibleLevelOperators + 1 ≤ q) : card (Fin (card (AlgebraicCoordinateData 𝓛)) × Option CompatibleLevelOperators) ≤ N * q := by
  rw [Fintype.card_prod (Fin (card (AlgebraicCoordinateData 𝓛))) (Option CompatibleLevelOperators), Fintype.card_option, Fintype.card_fin]
  have := relation_generator_set h
  calc card (AlgebraicCoordinateData 𝓛) * (card CompatibleLevelOperators + 1) ≤ card (AlgebraicCoordinateData 𝓛) * q := Nat.mul_le_mul_left _ h3
    _ ≤ N * q := Nat.mul_le_mul_right _ (by omega)
lemma card_extended_indices_le (h3 : 𝓛.b + 2 * 𝓛.T + 1 ≤ q) :
    card (modular_matrix_space 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.complex_parameter_condition_1) × (𝓛.iterated_ratio_closure ⊕ 𝓛.EvenHeightInequalities × Option 𝓛.PrimeAdicLiftingHypotheses) ⊕
      (𝓛.integer_index ⊕ Fin 𝓛.ArithmeticProjectorData × Bool ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction) × Option (Fin 𝓛.b))) ≤ 5 * (N * q) := by
  have e : card (modular_matrix_space 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.complex_parameter_condition_1) × (𝓛.iterated_ratio_closure ⊕ 𝓛.EvenHeightInequalities × Option 𝓛.PrimeAdicLiftingHypotheses) ⊕
      (𝓛.integer_index ⊕ Fin 𝓛.ArithmeticProjectorData × Bool ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction) × Option (Fin 𝓛.b))) = card 𝓛.fin_200 * card 𝓛.iterated_ratio_closure + card ((𝓛.fin_200 × 𝓛.EvenHeightInequalities) × Option 𝓛.PrimeAdicLiftingHypotheses) +
      card (𝓛.NormalizedWeightCoordinates × Option (Fin 𝓛.b)) + 2 ^ 𝓛.T := by
    simp only [FiniteAdditiveEncoding.fin_200, FiniteAdditiveEncoding.NormalizedWeightCoordinates, FiniteAdditiveEncoding.integer_index, FiniteAdditiveEncoding.PrimeAdicLiftingHypotheses, Fintype.card_prod, Fintype.card_sum, Fintype.card_option,
      Fintype.card_fin, Fintype.card_bool, valuation_det_le_of_span]
    ring
  have := countable_tuples_with_range h
  have := card_weight_indices_le h (q := q) (by omega)
  have := eli_100 h (q := q) (by omega)
  have := weighted_product_bound_2 h
  have : N ≤ N * q := Nat.le_mul_of_pos_right _ (by omega)
  omega
lemma lie_word_functional_of_graph_condition (h3 : card CompatibleLevelOperators + 𝓛.b + 2 * 𝓛.T + 100 ≤ q) :
    card ((((𝓛.fin_200 × (𝓛.iterated_ratio_closure ⊕ 𝓛.EvenHeightInequalities × ((Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses) ⊕ Option CompatibleLevelOperators ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (AlgebraicCoordinateData 𝓛)) × Option CompatibleLevelOperators) ⊕
      (𝓛.fin_200 × 𝓛.EvenHeightInequalities) × Option 𝓛.PrimeAdicLiftingHypotheses) ⊕ 𝓛.NormalizedWeightCoordinates × Option (Fin 𝓛.b)) +
    (s + 16 * 2 ^ card Empty + 3 * N * q ^ 4 + 3 * N * q ^ 4 + 3 * N * q ^ 4 +
      card (modular_matrix_space 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.complex_parameter_condition_1) × (𝓛.iterated_ratio_closure ⊕ 𝓛.EvenHeightInequalities × Option 𝓛.PrimeAdicLiftingHypotheses) ⊕
        (𝓛.integer_index ⊕ Fin 𝓛.ArithmeticProjectorData × Bool ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction) × Option (Fin 𝓛.b)))) ≤ s + N * q ^ 100 := by
  have e : card ((((𝓛.fin_200 × (𝓛.iterated_ratio_closure ⊕ 𝓛.EvenHeightInequalities × ((Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses) ⊕ Option CompatibleLevelOperators ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (AlgebraicCoordinateData 𝓛)) × Option CompatibleLevelOperators) ⊕
      (𝓛.fin_200 × 𝓛.EvenHeightInequalities) × Option 𝓛.PrimeAdicLiftingHypotheses) ⊕ 𝓛.NormalizedWeightCoordinates × Option (Fin 𝓛.b)) = card 𝓛.fin_200 * card (𝓛.iterated_ratio_closure ⊕ 𝓛.EvenHeightInequalities × ((Bool ⊕ 𝓛.PrimeAdicLiftingHypotheses) ⊕ Option CompatibleLevelOperators ⊕ Unit)) + 1 +
      card (Fin (card (AlgebraicCoordinateData 𝓛)) × Option CompatibleLevelOperators) + card ((𝓛.fin_200 × 𝓛.EvenHeightInequalities) × Option 𝓛.PrimeAdicLiftingHypotheses) +
      card (𝓛.NormalizedWeightCoordinates × Option (Fin 𝓛.b)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit]
  have finite_prime_condition_of_max_valuation_diff : 3 * N * q ^ 4 = 3 * (N * q ^ 4) := by ring
  rw [e, finite_prime_condition_of_max_valuation_diff, Fintype.card_empty, pow_zero]
  have := relation_plane_value h (q := q) (CompatibleLevelOperators := CompatibleLevelOperators) (by omega)
  have := exists_finsupp_finite_place_exponents h (q := q) (CompatibleLevelOperators := CompatibleLevelOperators) (by omega)
  have := card_weight_indices_le h (q := q) (by omega)
  have := eli_100 h (q := q) (by omega)
  have := card_extended_indices_le h (q := q) (by omega)
  have hq : 2 ≤ q := by omega
  have shifted_commutator_sandwich_eq_zero : N * q ≤ N * q ^ 4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) q)
  have mul_106 : 20 * (N * q ^ 4) ≤ N * q ^ 100 :=
    calc 20 * (N * q ^ 4) = N * (20 * q ^ 4) := by ring
      _ ≤ N * (q ^ 96 * q ^ 4) := by gcongr; exact le_trans (by norm_num) (Nat.pow_le_pow_left hq 96)
      _ = N * q ^ 100 := by ring
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 100 ≤ N * q :=
    le_trans (by omega) (Nat.le_mul_of_pos_left q (le_trans Nat.one_le_two_pow (weighted_product_bound_2 h)))
  omega
end has_hilbert_growth

end square_corner_polynomial_order_condition
end
end Ari_102.PolynomialEliminationData
