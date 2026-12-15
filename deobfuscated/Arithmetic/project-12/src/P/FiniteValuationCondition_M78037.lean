import P.IsTermBinaryApply_M90886

noncomputable section

namespace w_arith.LevelSeven_1

open Classical w_arith.PolyValuations w_arith.BaseValGeom Equiv

theorem finite_valuation_condition_14 : valuation_sum_condition := by
  intro hP hL hA hT h0 h1 K F _ _ _ _ _ D u hs hu B hB C
  obtain ⟨⟨I, hI⟩, height_ratio_le⟩ := hP K F D u hs hu B hB C
  have hI0 : I = ∅ := by
    by_contra eva_108
    obtain ⟨σ, x, hm, hlt, exists_linear_derivation_matrix⟩ :=
      hL K F D u hs hu B hB C I (Set.nonempty_iff_ne_empty.2 eva_108) hI
    rcases exists_linear_derivation_matrix with rfl | rfl
    · exact hA K F D u hs hu B hB C hI σ x hm hlt
    · exact hT K F D u hs hu B hB C σ x hI hm hlt
  subst hI0
  refine ⟨hI, ?_⟩
  rcases height_ratio_le with hd | hq
  · have h_loc_18164 : binary_value_condition_1 (fun _ => 7) := by
      refine ⟨fun _ => ⟨3, rfl⟩, ?_, fun σ => Or.inl ?_⟩
      · simp
        norm_num
      · simp [Nat.lcm_self]
        norm_num
    by_cases hz : ∃ x, ¬ exists_transformed_value_lt_threshold D (C.S x).wei_121 u
    · exact absurd hd (h0 K F D u hs hu B hB C hI hz _ h_loc_18164)
    · push Not at hz
      exact absurd hd (h1 K F D u hs hu B hB C hI hz _ h_loc_18164)
  · exact hq

end w_arith.LevelSeven_1
