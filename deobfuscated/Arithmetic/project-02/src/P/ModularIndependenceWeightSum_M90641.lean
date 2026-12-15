import P.AdmissibleSubobjectAction_M14858

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem modular_independence_weight_sum : subobject_modular_independence_condition := by
  intro n D m power_growth_estimate_of_le_pow degree_expression_le_exp sum norm_sq_mul_pow_le_sum_of_squares
  have cut : ∀ k ≤ n, ∑ i ∈ range k, m i + ∑ i ∈ Ico k n, m i = D ∧ k * ∑ i ∈ Ico k n, m i ≤ ∑ i ∈ range n, m i * i :=
    fun k hk => ⟨(sum_range_add_sum_Ico _ hk).trans sum, by
      rw [mul_sum, ← sum_range_add_sum_Ico _ hk]
      exact le_add_left (sum_le_sum fun i hi => mul_comm (m i) i ▸ Nat.mul_le_mul_right _ (mem_Ico.1 hi).1)⟩
  obtain ⟨a1, a2⟩ := cut 1 (by omega)
  rcases lt_or_ge D 10 with h | h
  · exact ⟨(Nat.mul_le_mul_right _ (by omega : n ≤ 2000)).trans (by omega), by omega⟩
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ : ∃ k, 2 * k ≤ n ∧ 10 * k ≤ D ∧ n ≤ 400 * k := ⟨max 1 (n / 200), by omega⟩
  obtain ⟨evr_100, blm_100⟩ := cut k (by omega)
  have def_100 := sum_le_card_nsmul (range k) _ _ fun i _ => norm_sq_mul_pow_le_sum_of_squares i
  rw [← mul_sum, card_range, smul_eq_mul] at def_100
  have par_102 := Nat.mul_le_mul_right D shifted_commutator_sandwich_eq_zero
  have auxiliary_height_bound : 3 * ∑ i ∈ range k, m i ≤ 3 * k + 2 * D := le_of_mul_le_mul_left (a := n) (by linarith) (by omega)
  have polynomial_matrix_data_1 : n * D ≤ 2000 * ∑ i ∈ range n, m i * i :=
    (Nat.mul_le_mul ad_mul_vec_eq_inclusion_mul_ad_mul_projection (by omega : D ≤ 5 * ∑ i ∈ Ico k n, m i)).trans (by linarith)
  refine ⟨(Nat.mul_le_mul_left n (by omega)).trans polynomial_matrix_data_1, fun h => ?_⟩
  have := Nat.mul_le_mul_left n h
  omega

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
