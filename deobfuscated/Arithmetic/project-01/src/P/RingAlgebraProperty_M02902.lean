module

public import P.RootTranslationCondition_M64109

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

theorem ring_algebra_property_1 : polynomial_degree_condition_29 := by
  intro g n n' r ι B S R K J L _ _ _ _ _ _ _ 𝒟 μ hrank z γ
  have one_mem : (1 : K) ∈ 𝒟.exists_polynomial_of_independent_ratios n := fun c => by
    simpa using pow_mem (𝒟.homogeneous_coordinate_mem c) n
  have h_linIndep_45 : ¬LinearIndependent R (fun k => Option.elim k ⟨1, one_mem⟩ z) := fun h => by
    have := h.cardinal_le_rank.trans hrank
    simp at this
  obtain ⟨c, hc, k, hk⟩ := Fintype.not_linearIndependent_iff.mp h_linIndep_45
  have exists_normalized_moment_derivative : 𝒟.translation_linear_map ⟨1, one_mem⟩ = 0 := by
    ext a
    simp [ApproximateRootTranslations.translation_linear_map]
  have hsum : ∑ j, c (some j) • 𝒟.translation_linear_map (z j) = 0 := by
    have := congrArg 𝒟.translation_linear_map hc
    simp only [Fintype.sum_option, Option.elim, map_add, map_smul, map_sum, exists_normalized_moment_derivative, smul_zero,
      zero_add, map_zero] at this
    exact this
  have eva_108 : (fun j => c (some j)) ≠ 0 := by
    intro h0
    have h_loc_23187 : ∀ j, c (some j) = 0 := fun j => congrFun h0 j
    have hnone : c none = 0 := by
      apply 𝒟.injective
      have := congrArg Subtype.val hc
      simpa [Fintype.sum_option, h_loc_23187, Algebra.smul_def] using this
    rcases k with _ | j
    · exact hk hnone
    · exact hk (h_loc_23187 j)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, eva_108, ?_⟩
  ext i
  simpa [Matrix.mulVec, dotProduct, mul_comm, map_sum] using congrArg (μ.form (γ i)) hsum

end w_arith.AbelianHeights_1.valuation_level_condition
