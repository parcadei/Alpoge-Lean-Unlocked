import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

theorem CartierDivisor.rank_eq_neg_degree_sub_degree {k F : Type} [Field k] [Field F] [Algebra k F] (D : CartierDivisor k F) :
    D.finrank_adjoin_le_card_of_galois_labels = (-D).divisor_degree_1 - D.divisor_degree_1 := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels CartierDivisor.divisor_degree_1
  rw [Finsupp.sum_neg_index (fun _ => by simp)]
  unfold Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro P _
  rcases le_total 0 (D P) with h | h
  · simp only [neg_neg]
    rw [max_eq_right h, max_eq_left (by omega)]; ring
  · simp only [neg_neg]
    rw [max_eq_left h, max_eq_right (by omega)]; ring

theorem divisor_valuation_condition_1 : intermediate_field_valuation_condition_63 := by
  intro h_loc_22298 int_109 hM hA hC hR k F _ _ _ _ a ha
  by_cases hcst : ∃ c : k, a = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hcst
    have hc : c ≠ 0 := by rintro rfl; simp at ha
    have h0 : hol_100 k (algebraMap k F c) = 0 := by
      ext P
      rw [holomorphic_order_eq_valuation_exponent int_109 ha, hC k F P c hc]
      rfl
    rw [h0]
    rfl
  push_neg at hcst
  have hinv : ∀ c : k, a⁻¹ ≠ algebraMap k F c := by
    intro c hc
    apply hcst c⁻¹
    rw [map_inv₀, ← hc, inv_inv]
  have hneg : hol_100 k a⁻¹ = -hol_100 k a := by
    ext P
    rw [holomorphic_order_eq_valuation_exponent int_109 (inv_ne_zero ha), Finsupp.neg_apply, holomorphic_order_eq_valuation_exponent int_109 ha, P.valuation_exponent_inv_3 hM ha]
  have hadj : IntermediateField.adjoin k {a⁻¹} = IntermediateField.adjoin k {a} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact inv_mem (IntermediateField.mem_adjoin_simple_self k a)
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      have := inv_mem (IntermediateField.mem_adjoin_simple_self k a⁻¹)
      rwa [inv_inv] at this
  rw [CartierDivisor.rank_eq_neg_degree_sub_degree, ← hneg, (h_loc_22298 k F a⁻¹ hinv).2, (h_loc_22298 k F a hcst).2, hadj]
  ring

end w_arith.IntermediateFieldIndependence_2
