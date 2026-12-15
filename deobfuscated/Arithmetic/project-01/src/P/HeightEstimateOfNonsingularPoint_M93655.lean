import P.RadicalMapMaximalIdealOfReducedFibers_M20961

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField w_arith.V.CoprimeSumHypotheses w_arith.RelativeForm_1
open w_arith.One (local_section_absolute_value_condition)

theorem height_estimate_of_nonsingular_point (hz : polynomial_height_condition_14) (hh : is_absolutely_irreducible)
    (hb : multivariate_height_bound) (hfc : is_algebraic_set) (hn : arithmetic_polynomial_degree_condition) (hfi : is_polynomial_locus)
    (hu : arithmetic_polynomial_height_condition) (he : has_projective_point_1) (hrel : has_affine_point) (hinf : transfer_condition_2)
    (hfin : is_polynomial_constraint) (height_one_of_maximal_1 : has_nonsingular_point) (hg : uniform_real_growth_condition) (hm : arithmetic_polynomial_evaluation_condition)
    (hx : polynomial_height_bound_1) (product_index_transfer : arithmetic_polynomial_coefficient_condition) (h_loc_15568 : place_selection_height_lower_bound) : number_field_polynomial_bound_9 := by
  intro hF hB hBD hQ hP hD hC F _ _ K k s r D W T θ y g 𝓛 c x V A J u infinite_place_bounds_1 κ₁ S ν L hk hs hK h_loc_10976
    h_loc_15266 hKW hθ hT h_le_8422 hL h_loc_14065 blo_104 hxJ intermediate_field_valuation_condition_holds_3 h_loc_1771 h_le_4109 stable_subspace_of_commuting_span h_loc_21788
  obtain ⟨h_lt_130, hsg, h_loc_16021⟩ := hb F K k s r W T y g 𝓛.γ c J hk hs hK h_loc_15266 hKW hT h_le_8422 blo_104
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (hz F s x V (J / k) hs (div_nonneg h_loc_16021 (Nat.cast_nonneg _)) h_loc_14065.ne_zero h_loc_14065.dual)
      intermediate_field_valuation_condition_holds_3
  obtain ⟨l₁, hl₁⟩ := hh hF hBD hQ F k s r g 𝓛 c x V A J hk hs h_lt_130 hsg h_loc_14065 h_loc_1771 blo_104 intermediate_field_valuation_condition_holds_3
  let d : NumberFieldBoundParameters F s r := ⟨K, D, W, T, y, hom_congruence_of_trace_nondegenerate 0 2 g, J, x, ν, L, u, infinite_place_bounds_1, κ₁⟩
  obtain ⟨π, hπ⟩ := hfc F s r d V h_loc_14065.ne_zero h_loc_14065.dual stable_subspace_of_commuting_span.1
  obtain ⟨φ, hφ, κ, τ, hcard, h_loc_1720, hsurj⟩ := hC s r K W hs hK hKW
  classical
  have h_loc_11874 : (⟨0, false, 0, .inl ⟨0, hs⟩⟩ : ValuativeRankOneBounds (Fin s ⊕ Fin r)).valuation_weight_bound W :=
    ⟨fun _ => by simp, fun _ => rfl, fun h => absurd h (by simp)⟩
  have eva_108 : Nonempty φ := ⟨(hsurj _ h_loc_11874 fun _ => finSumFinEquiv.symm).choose⟩
  let cls : ValuativeRankOneBounds (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ :=
    fun κ' τ' => if h : κ'.valuation_weight_bound W then (hsurj κ' h τ').choose else Classical.choice eva_108
  let ch : OrderedIndexShapes s r φ := ⟨π, l₁, κ, τ, cls⟩
  have hp : finite_place_matrix_condition d k θ g 𝓛 c V A S :=
    ⟨hk, hs, hr, hK, h_loc_10976, h_loc_15266, hKW, hθ, hT, h_le_8422, hL, h_loc_14065, blo_104, hxJ, intermediate_field_valuation_condition_holds_3, h_loc_1771, h_le_4109, stable_subspace_of_commuting_span, h_loc_21788,
      rfl⟩
  have hc : ordered_shape_condition d g ch := by
    refine ⟨h_loc_1720, fun κ' h τ' => ?_, hπ, hl₁⟩
    have h_mem_1036 : cls κ' τ' = (hsurj κ' h τ').choose := by
      have h' : κ'.valuation_weight_bound W := h
      simp only [cls]
      split_ifs
      rfl
    show κ (cls κ' τ') = κ' ∧ τ (cls κ' τ') = τ'
    rw [h_mem_1036]
    exact (hsurj κ' h τ').choose_spec
  refine ⟨φ, hφ, d.exists_bounded_multiplicities ch, hcard, hn hF hQ F s r φ d k θ g 𝓛 c V A S ch hp hc, fun e =>
    ⟨d.specialization_at_marked_point ch e, d.infinite_place_label_1 ch, d.finite_place_index ch, rfl,
      hfi hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, hu hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      he hF hQ hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hrel F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hinf hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hfin hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, fun j hj => ?_⟩⟩
  cases j with
  | none => exact product_index_transfer h_loc_15568 F s r φ d k θ g 𝓛 c V A S ch hp hc e
  | some j' => exact height_one_of_maximal_1 hP hD hg hm hx F s r φ d k θ g 𝓛 c V A S ch hp hc e j' (hj j' rfl)

end w_arith.FixedDegree_1
