import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

namespace FieldFinsupp

private theorem place_eq_of_ring_eq {k F : Type} [Field k] [Field F] [Algebra k F] {P Q : Place_1 k F}
    (h : P.R = Q.R) : P = Q := by
  cases P; cases Q; cases h; rfl

private theorem weight_single_1 {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place_1 k F)
    (n : ℤ) : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single P n : CartierDivisor k F) = n := by
  simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum_single_index]

end FieldFinsupp

open FieldFinsupp in
theorem finsupp_valuation_of_algebraic_conditions : riemann_roch_large_degree_formula → curve_function_field_infinite_places → valuation_extension_condition_163 := by
  intro h_le_986 finite_point_modification h_le_2234 _ hPl _ _ _ _ k F k' F' _ _ _ _ _ _ _ _ _ _ _ hC hC' h_arg_3723
  have := hC
  have := hC'
  have : Nonempty (Place_1 k F) := by
    have := finite_point_modification k F
    infer_instance
  obtain P := Classical.arbitrary (Place_1 k F)
  obtain ⟨P', hP', hU⟩ := (hPl k F k' F' hC hC' h_arg_3723).2 P
  set n : ℤ := ((2 * prime_matrix_condition_of_siegel_geometry k F + 2 * prime_matrix_condition_of_siegel_geometry k' F' : ℕ) : ℤ) with hn
  have h1 : ∀ (Q : Place_1 k F) (Q' : Place_1 k' F'), Q'.R.comap (algebraMap F F') = Q.R →
      (Finsupp.single P' n : CartierDivisor k' F') Q' = (Finsupp.single P n : CartierDivisor k F) Q := by
    intro Q Q' hQ
    by_cases hq : P = Q
    · subst hq
      simp [hU Q' hQ]
    · have hq' : P' ≠ Q' := by
        rintro rfl
        exact hq (place_eq_of_ring_eq (hP'.symm.trans hQ))
      simp [hq, hq']
  have h2 : ∀ Q' : Place_1 k' F', (∀ Q : Place_1 k F, Q'.R.comap (algebraMap F F') ≠ Q.R) →
      (Finsupp.single P' n : CartierDivisor k' F') Q' = 0 := by
    intro Q' hQ
    have hq : P' ≠ Q' := by
      rintro rfl
      exact hQ P hP'
    simp [hq]
  have h_loc_5482 := h_le_2234 k F k' F' hC hC' h_arg_3723 _ _ h1 h2
  have hF := h_le_986 k F (Finsupp.single P n) (by rw [weight_single_1]; omega)
  have hF' := h_le_986 k' F' (Finsupp.single P' n) (by rw [weight_single_1]; omega)
  rw [weight_single_1] at hF hF'
  rw [h_loc_5482] at hF'
  omega

end w_arith.IntermediateFieldIndependence_2
