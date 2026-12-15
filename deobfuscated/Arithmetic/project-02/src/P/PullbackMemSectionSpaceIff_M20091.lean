import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

section

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E]

private theorem exists_place_above_2 (hS : interpolation_intermediate_field_poly_condition) (P : Place_1 k F) :
    ∃ Q : Place_1 k E, Q.rank_preserving_evaluation_bound F = P ∧ 0 < Q.exists_integral_tuple_nonvanishing F := by
  obtain ⟨S, hmem, hsum⟩ := hS k F E P
  have eva_108 : ∑ Q ∈ S, Q.exists_integral_tuple_nonvanishing F ≠ 0 := by
    rw [hsum]
    exact Module.finrank_pos.ne'
  obtain ⟨Q, hQ, h_ne_zero_368⟩ := Finset.exists_ne_zero_of_sum_ne_zero eva_108
  exact ⟨Q, (hmem Q).mpr hQ, Nat.pos_of_ne_zero h_ne_zero_368⟩

private theorem pullback_mem_section_space_iff (hR : valuation_scaling_in_finite_extensions) (hS : interpolation_intermediate_field_poly_condition) (hI : intermediate_field_polynomial_property) (D : CartierDivisor k F)
    (D' : CartierDivisor k E) (hD : ∀ Q : Place_1 k E, D' Q = (Q.exists_integral_tuple_nonvanishing F : ℤ) * D (Q.rank_preserving_evaluation_bound F)) (f : F) :
    algebraMap F E f ∈ galois_double_theta_translate k D' ↔ f ∈ galois_double_theta_translate k D := by
  rw [hI k E, hI k F]
  by_cases hf : f = 0
  · subst hf
    simp [Place_1.finrank_le_sum_local_contributions]
  have hf' : algebraMap F E f ≠ 0 := (map_ne_zero _).mpr hf
  simp only [Place_1.finrank_le_sum_local_contributions, hf, hf', false_or, hD]
  constructor
  · intro h P
    obtain ⟨Q, rfl, hpos⟩ := exists_place_above_2 (E := E) hS P
    have h1 := h Q
    rw [hR k F E Q f hf] at h1
    have h_lt_1150 : (0 : ℤ) < Q.exists_integral_tuple_nonvanishing F := by exact_mod_cast hpos
    nlinarith
  · intro h Q
    rw [hR k F E Q f hf]
    have h1 := h (Q.rank_preserving_evaluation_bound F)
    have hnn : (0 : ℤ) ≤ Q.exists_integral_tuple_nonvanishing F := by positivity
    nlinarith

end

theorem finite_valuation_condition_17 : intermediate_field_valuation_condition_21 := by
  intro hR hS hI _ _ _ _ _ k F E _ _ _ _ _ _ _ _ _ _ D D' hD f
  exact pullback_mem_section_space_iff hR hS hI D D' hD f

end w_arith.IntermediateFieldIndependence_2
