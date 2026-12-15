import P.ResidueCongrMul_M50120

namespace w_arith.IntermediateFieldIndependence_2

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem Place_1.valuation_eq_exp_neg_order (P : Place_1 k F) : P.valuation_pow_degree_le_of_total_degree_le 0 = 0 := by
  unfold Place_1.valuation_pow_degree_le_of_total_degree_le
  simp only [ZeroMemClass.zero_mem, if_true]
  unfold Place_1.valuation_index
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

theorem Frame.deriv_ne_zero_of_order_one_1 (hC : place_order_of_nonzero_constant_eq_zero) (hE : frame_nonempty_of_pos) (hO : interpolation_polynomial_extension_condition) (Φ : Frame k F)
    (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : Φ.D z ≠ 0 := by
  have hnc : ∀ c : k, z ≠ algebraMap k F c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, P.valuation_eq_exp_neg_order] at hz
      exact absurd hz (by norm_num)
    · rw [hc, hC k F P c h0] at hz
      exact absurd hz (by norm_num)
  obtain ⟨ReductionBounds, hDz⟩ := hE k F z hnc
  intro h
  have hD := hO k F ReductionBounds Φ.D z hDz
  rw [h, zero_smul] at hD
  have := Φ.hD
  rw [hD] at this
  simp at this

theorem Frame.canonical_order_of_uniformizer (hC : place_order_of_nonzero_constant_eq_zero) (hE : frame_nonempty_of_pos) (hO : interpolation_polynomial_extension_condition) (hK : interpolation_polynomial_descent_condition) (Φ : Frame k F)
    (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : Φ.D z ≠ 0 ∧ Φ.K P = -(P.valuation_pow_degree_le_of_total_degree_le (Φ.D z)) :=
  ⟨Φ.deriv_ne_zero_of_order_one_1 hC hE hO P hz, hK k F Φ P z hz⟩

end w_arith.IntermediateFieldIndependence_2
