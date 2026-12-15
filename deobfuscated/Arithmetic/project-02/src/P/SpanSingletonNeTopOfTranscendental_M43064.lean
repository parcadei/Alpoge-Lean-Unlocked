import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

private theorem span_singleton_ne_top_of_transcendental {k F : Type} [Field k] [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) :
    Ideal.span {(⟨x, Algebra.subset_adjoin rfl⟩ : (Algebra.adjoin k {x}).toSubring)} ≠ ⊤ := by
  intro h
  rw [Ideal.span_singleton_eq_top] at h
  obtain ⟨⟨y, hy⟩, hxy⟩ := isUnit_iff_exists_inv.mp h
  have hy' : y ∈ Algebra.adjoin k {x} := hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨p, rfl⟩ := hy'
  have com_102 : x * Polynomial.aeval x p = 1 := congrArg Subtype.val hxy
  have house_zero_2 : Polynomial.aeval x (Polynomial.X * p - 1) = 0 := by
    simp [com_102]
  have hp := (transcendental_iff.mp hx) _ house_zero_2
  have hc := congrArg (fun q => Polynomial.coeff q 0) hp
  simp at hc

theorem valuation_field_comparison_5 : valuation_restriction_property_2 := by
  intro _ h_arg_8161 _ h_arg_14470 k F _ _ _ _ x hx
  have trace_bound_of_entry_bounds := (h_arg_8161 k F x hx).1
  have hx0 : x ≠ 0 := by simpa using hx 0
  obtain ⟨V, h_loc_752, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _
    (span_singleton_ne_top_of_transcendental trace_bound_of_entry_bounds)
  have hxV : x ∈ V.nonunits := hV ⟨_, Ideal.subset_span rfl, rfl⟩
  rw [ValuationSubring.mem_nonunits_iff] at hxV
  have h_loc_23743 : x ∈ V := (V.valuation_le_one_iff x).mp hxV.le
  have h_mem_2192 : x⁻¹ ∉ V := by
    intro h
    have h1 := (V.valuation_le_one_iff x⁻¹).mpr h
    rw [map_inv₀] at h1
    have hpos : 0 < V.valuation x := by
      rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
      exact hx0
    exact absurd hxV (not_lt.mpr ((inv_le_one₀ hpos).mp h1))
  let P : Place_1 k F :=
    { R := V
      coefficient_map_eq := fun c => h_loc_752 (Subalgebra.algebraMap_mem (Algebra.adjoin k {x}) c)
      ne_top := fun h => h_mem_2192 (h ▸ ValuationSubring.mem_top _) }
  refine ⟨P, ?_⟩
  have h_loc_11950 : P.valuation_pow_degree_le_of_total_degree_le x = (P.valuation_index x : ℤ) := by
    simp only [Place_1.valuation_pow_degree_le_of_total_degree_le]
    exact ite_eq_left_iff.mpr fun h => absurd h_loc_23743 h
  rw [h_loc_11950, Nat.cast_pos, Nat.pos_iff_ne_zero]
  intro hn
  apply h_mem_2192
  have has_independent_restrictions : P.finrank_le_sum_local_contributions 0 x⁻¹ := by
    right
    have : P.valuation_pow_degree_le_of_total_degree_le x⁻¹ = -(P.valuation_index x⁻¹⁻¹ : ℤ) := by
      simp only [Place_1.valuation_pow_degree_le_of_total_degree_le]
      exact ite_eq_right_iff.mpr fun h => absurd h h_mem_2192
    rw [this, inv_inv, hn]
    simp
  exact (h_arg_14470 k F P x⁻¹).mpr has_independent_restrictions

end w_arith.IntermediateFieldIndependence_2
