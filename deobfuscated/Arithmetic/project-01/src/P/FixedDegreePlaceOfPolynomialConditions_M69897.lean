import P.PolynomialHeightBound_M83515

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField w_arith.V.CoprimeSumHypotheses w_arith.RelativeForm_1
open w_arith.One (local_section_absolute_value_condition)

theorem fixed_degree_place_of_polynomial_conditions (hq : multivariate_elimination_condition_3) (hf : finite_place_coordinate_bound)
    (hm : block_matrix_transfer) (hc : bounded_valuation_weight_enumeration) (hs : valuative_matrix_polynomial_condition) (hp : number_field_polynomial_bound_9) :
    fixed_degree_place_criterion := by
  intro hF hB hBD hQ hP hLK hM hD F _ _ K k s r D W T θ y g 𝓛 c x V A J hk hs0 hK h_loc_10976 h_loc_15266 hKW
    hθ hT h_le_8422 hL h_loc_14065 blo_104 hx intermediate_field_valuation_condition_holds_3
  have hx0 := h_loc_14065.ne_zero
  have : Nonempty (Fin s ⊕ Fin r) := ⟨.inl ⟨0, hs0⟩⟩
  have h_le_4512 : K ≤ W := le_trans (Nat.lt_pow_self (by omega : 1 < K + 1)).le hKW
  obtain ⟨u, infinite_place_bounds_1, κ₁, S, hk'⟩ := hLK F (Fin s ⊕ Fin r) K D W x J (by simpa using hK) (by omega)
    (by omega) hx0 (hs hF F K W g 𝓛.γ c J h_le_4512 h_le_8422 blo_104) hx
  have hΦ := hf F _ K D W x J u infinite_place_bounds_1 κ₁ S hx0 hk'
  obtain ⟨ν, L, hν, hL'⟩ := hm hM F k s r x V _ S J hk hx0 h_loc_14065.dual hΦ intermediate_field_valuation_condition_holds_3
  exact hp hF hB hBD hQ hP hD hc F K k s r D W T θ y g 𝓛 c x V A J u infinite_place_bounds_1 κ₁ S ν L hk hs0 hK h_loc_10976
    h_loc_15266 hKW hθ hT h_le_8422 hL h_loc_14065 blo_104 hx intermediate_field_valuation_condition_holds_3 (hq F s r g 𝓛 c x V A hL (by omega) h_loc_14065) hk' hν hL'

end w_arith.FixedDegree_1
