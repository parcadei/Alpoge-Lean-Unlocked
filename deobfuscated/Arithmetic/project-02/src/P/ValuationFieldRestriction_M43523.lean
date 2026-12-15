import P.FinrankZeroDivisorSpace_M43554

namespace w_arith.IntermediateFieldIndependence_2

theorem valuation_field_restriction_1 : valuation_descent_property_1 := by
  intro hR1 h_loc_4259 h_loc_21359 hN hI hL hC k F _ _ _ _ Φ E
  obtain ⟨γ, hγ⟩ := hR1 k F
  have h0 := (hγ 0).2
  rw [h_loc_4259 k F Φ 0, sub_zero, finrank_zero_divisor_space hN hI hC] at h0
  have hd : (0 : CartierDivisor k F).finrank_adjoin_le_card_of_galois_labels = 0 := by unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels; simp
  rw [hd] at h0
  have hg : (prime_matrix_condition_of_siegel_geometry k F : ℤ) = γ := by
    unfold prime_matrix_condition_of_siegel_geometry
    rw [h_loc_21359 k F Φ]
    push_cast at h0
    linarith
  have hE := (hγ E).2
  rw [h_loc_4259 k F Φ E] at hE
  rw [hg]
  exact hE

end w_arith.IntermediateFieldIndependence_2
