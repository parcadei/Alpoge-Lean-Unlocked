import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

theorem linear_independent_of_local_matrix (hFE : frame_nonempty_of_pos) {k F : Type} [Field k] [Field F] [Algebra k F] [hK : IsCurveFunctionField k F] :
    Nonempty (Frame k F) := by
  obtain ⟨x, hx, -⟩ := hK.group_scheme_of_fiber_conditions
  have hnc : ∀ c : k, x ≠ algebraMap k F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hFE k F x hnc
  exact ⟨⟨x, D, hD⟩⟩

theorem CartierDivisor.weight_single_1 {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place_1 k F) (n : ℤ) :
    CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single P n : CartierDivisor k F) = n := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
  exact Finsupp.sum_single_index rfl

theorem field_finsupp_valuation_condition : valuation_subextension_criterion := by
  intro h_loc_4634 h_loc_18421 hDN h_le_8086 h_loc_3728 hI h_loc_1639 int_109 hM hFE hIP
  have h_loc_693 : riemann_roch_large_degree_formula := by
    intro k F _ _ _ _ E hE
    obtain ⟨Φ⟩ := linear_independent_of_local_matrix hFE (k := k) (F := F)
    have h := h_loc_4634 k F Φ E
    have h_loc_1907 : (Φ.K - E).finrank_adjoin_le_card_of_galois_labels < 0 := by
      rw [CartierDivisor.total_degree_aeval_le_of_affine_1, h_loc_18421 k F Φ]; omega
    rw [hDN k F _ h_loc_1907, finrank_bot] at h
    push_cast at h
    omega
  refine ⟨h_loc_693, ?_, ?_⟩
  · intro k F _ _ _ _ E P hE
    have h1 := h_loc_693 k F E (by omega)
    have h2 := h_loc_693 k F (E - Finsupp.single P 1) (by rw [CartierDivisor.total_degree_aeval_le_of_affine_1, CartierDivisor.weight_single_1]; omega)
    rw [CartierDivisor.total_degree_aeval_le_of_affine_1, CartierDivisor.weight_single_1] at h2
    omega
  · intro k F _ _ _ _ E hE
    have := hIP k F
    obtain ⟨P⟩ : Nonempty (Place_1 k F) := inferInstance
    set A : CartierDivisor k F := E - (E.finrank_adjoin_le_card_of_galois_labels + 1) • Finsupp.single P 1 with hA
    have h_mem_1346 : A.finrank_adjoin_le_card_of_galois_labels = -1 := by
      rw [hA, CartierDivisor.total_degree_aeval_le_of_affine_1, CartierDivisor.integral_relation_over_fraction_field, CartierDivisor.weight_single_1]; ring
    have h_loc_3018 : A ≤ E := by
      intro Q
      rw [hA, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      have : 0 ≤ (Finsupp.single P (1 : ℤ)) Q := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      nlinarith
    have h := h_loc_3728 k F A E h_loc_3018
    rw [hDN k F A (by omega), finrank_bot, CartierDivisor.total_degree_aeval_le_of_affine_1, h_mem_1346] at h
    push_cast at h
    omega

end w_arith.IntermediateFieldIndependence_2
