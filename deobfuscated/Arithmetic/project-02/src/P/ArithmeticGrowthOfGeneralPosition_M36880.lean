import P.ExistsBihomogeneousCoordinates_M21824

noncomputable section
namespace w_arith.UniformTestBounds.separates_subsets
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor
open ValuedFieldSums

theorem arithmetic_growth_of_general_position (h : GeneralPositionHypotheses) : arithmetic_growth_condition := by
  intro K L _ _ _ _ Φ d S W U hW norm_bound_operator_action
  obtain ⟨γ, g⟩ := h.general_position K L Φ d S
  obtain ⟨τ, c⟩ := h.valuation_tuple_compatibility_1 K L Φ d S W hW
  obtain ⟨y, n, -, e⟩ := c U fun a => (norm_bound_operator_action a).2
  obtain ⟨m, hm, V, s, relation_term_self_adjoint_projection, u, r⟩ := Φ.relative_function_field_iff_valuation_patch_cover ⊤ y trivial
  obtain ⟨v, wed_100⟩ := ex (abs_val_eq_one_of_valuation_eq_one n.1 u).2.1
  refine ⟨m, hm, v * γ y ^ m, γ y, size g n, by rw [map_mul, quadratic_valuation_bound n u wed_100, one_mul, map_pow], fun U' c' => ?_⟩
  obtain ⟨z, n', sp, -⟩ := c U' c'
  refine ⟨γ z, size g n', ?_⟩
  have w := mul wed_100 (pow ((g y n.1).2.1 z n'.1) m)
  rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ (kernel_coordinate_ne_zero (exists_bihomogeneous_coordinates _).2.1 y))] at w
  have := (U'.valuation_le_one_iff _).2 (normalized_relation_descent (n'.2 _ (r z (sp.mem_open V.2 (e norm_bound_operator_action ▸ relation_term_self_adjoint_projection))).1) w)
  rwa [div_pow, ← mul_div_assoc, map_div₀, map_pow,
    div_le_one₀ (pow_pos (zero_lt_iff.2 (by simpa using (g z n'.1).1)) _)] at this

end w_arith.UniformTestBounds.separates_subsets
