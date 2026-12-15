import P.CommonValuationCriteria_M26430

namespace w_arith.IntermediateFieldIndependence_2

open IntermediateField

theorem real_valuation_extension_criterion : valuation_divisibility_condition := by
  intro c hR L Ω _ _ _ t hb N b
  obtain ⟨hme_108, π, -, -, h_loc_11950⟩ := hR L Ω t hb N
  have hmem : ∀ a ∈ L⟮t⟯, a ∈ N.1 := fun a ha => N.1.algebraMap_mem ⟨a, ha⟩
  have h_loc_4764 : t ∈ N.1 := hmem t (mem_adjoin_simple_self L t)
  have hu0 : 0 ≤ b.exists_adjoin_coeffs_of_valuation_cover N := Real.sInf_nonneg fun x hx => hx.1.le
  have hpos : 0 < b.exists_adjoin_coeffs_of_valuation_cover N := by
    refine lt_of_le_of_ne hu0 fun h0 => ?_
    have hz : ∀ a ∈ N.1, eta_100 (b.1 a) = 0 := fun a ha => by
      rw [show a = ((⟨a, ha⟩ : N.1) : Ω) from rfl, h_loc_11950 b ⟨a, ha⟩, ← h0, mul_zero]
    rcases b.2.2 with h | ⟨c', hc'⟩
    · rw [hz t h_loc_4764] at h; norm_num at h
    · have hm : t - algebraMap L Ω c' ∈ N.1 := by
        refine N.1.sub_mem h_loc_4764 (hmem _ ?_)
        exact IntermediateField.algebraMap_mem L⟮t⟯ c'
      rw [hz _ hm] at hc'; norm_num at hc'
  refine ⟨hpos, ?_, fun a ha => ⟨(π b).valuation_pow_degree_le_of_total_degree_le ⟨a, ha⟩, h_loc_11950 b ⟨a, ha⟩⟩⟩
  have := hme_108
  obtain ⟨z, hz⟩ := c.algebraic_extension_condition_3 L N.1 (π b)
  refine ⟨z, z.2, ?_⟩
  rw [h_loc_11950 b z, hz]
  simp

end w_arith.IntermediateFieldIndependence_2
