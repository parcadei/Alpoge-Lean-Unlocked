import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

theorem finrank_zero_divisor_space (hN : constant_of_place_condition) (hI : intermediate_field_polynomial_property) (hC : place_order_of_nonzero_constant_eq_zero) {k F : Type} [Field k] [Field F]
    [Algebra k F] [IsCurveFunctionField k F] : Module.finrank k (galois_double_theta_translate k (0 : CartierDivisor k F)) = 1 := by
  have h : galois_double_theta_translate k (0 : CartierDivisor k F) = Submodule.span k {(1 : F)} := by
    apply le_antisymm
    · intro f hf
      rw [hI k F] at hf
      obtain ⟨c, rfl⟩ := hN k F f (fun P => by simpa using hf P)
      rw [Submodule.mem_span_singleton]
      exact ⟨c, by rw [Algebra.smul_def, mul_one]⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      have := constant_mem_zero_divisor_space hI hC (F := F) (1 : k)
      simpa using this
  rw [h, finrank_span_singleton one_ne_zero]

theorem valuation_field_descent : valuation_comparison_property_2 := by
  intro h_loc_4634 hN hI hL hC k F _ _ _ _ Φ
  have h0 := h_loc_4634 k F Φ 0
  have hK := h_loc_4634 k F Φ Φ.K
  rw [sub_zero, finrank_zero_divisor_space hN hI hC] at h0
  rw [sub_self, finrank_zero_divisor_space hN hI hC] at hK
  have hd : (0 : CartierDivisor k F).finrank_adjoin_le_card_of_galois_labels = 0 := by unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels; simp
  rw [hd] at h0
  push_cast at h0 hK
  linarith

end w_arith.IntermediateFieldIndependence_2
