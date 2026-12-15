import P.PolynomialParameterBoundOfPowLe_M82316
import P.PullbackPlaceIff_M33241
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem valued_extension_hypothesis_holds_1 : valued_extension_hypothesis_1 := by
  intro hC hK L Ω F _ _ _ _ _ _ b S V hb hV β hβ C t g g' ht
  have k := hK L Ω F b S V hb hV
  have t0 : t ≠ 0 := by rintro rfl; exact ht.2 (by simp)
  obtain ⟨u, u0, hu, u1, mem_subfield_of_algebraic_sequence⟩ : ∃ u : F, u ≠ 0 ∧ (∀ x, C x → x.valuation_pow_degree_le_of_total_degree_le u = 0) ∧ V.v β.1 u = 1 ∧ V.v (S.adj_100 β).1 u < 1 := by
    obtain ⟨c, hc⟩ := k.scale β.1 t t0
    have c0 : c ≠ 0 := by rintro rfl; simp at hc
    have h0 : c • t ≠ 0 := smul_ne_zero c0 t0
    have h1 : ∀ x, C x → x.valuation_pow_degree_le_of_total_degree_le (c • t) = 0 := fun x hx => by
      rw [Algebra.smul_def, x.valuation_mul_constant hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition c0, ht.1 x hx]
    have h2 : V.v (S.adj_100 β).1 (c • t) ≠ 1 := fun h => ht.2 (by
      rw [← hc, k.smul, k.smul] at h
      exact (mul_left_cancel₀ (by simpa using c0) h).symm)
    rcases h2.lt_or_gt with h | h
    · exact ⟨_, h0, h1, hc, h⟩
    · exact ⟨_, inv_ne_zero h0, fun x hx => by rw [x.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 h0, h1 x hx, neg_zero], by simp [hc],
        by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩
  have exists_computable_phase_bound : ∀ a ∈ V.Loc β C, V.v (S.adj_100 β).1 a < 1 → V.padic_matrix_polynomial_condition β a := fun a ha h =>
    (pullback_place_iff hC).2 ⟨ha.2.1, (g.value a ha).1, by
      rw [evaluation_eq_adjoint_of_local hb g g' ha]; exact ((pullback_place_iff hC).1 (padic_polynomial_condition_of_small hV h)).2.2⟩
  have tendsto_inv_pow_at_top_zero := (hV.valuation_eq_one_iff_red_ne_zero u1.le).1 u1
  have he := (β.2.filtration_iff_le_valuation tendsto_inv_pow_at_top_zero).1 (exists_computable_phase_bound u ⟨fun x hx => Or.inr (hu x hx).ge, u1.le, mem_subfield_of_algebraic_sequence.le⟩ mem_subfield_of_algebraic_sequence).2
  have p2 : 0 < V.v (S.adj_100 β).1 u := by simpa [pos_iff_ne_zero] using u0
  refine ⟨_, p2, fun a ha h1 => not_lt.1 fun h => ?_⟩
  obtain ⟨e, lie_bracket_eq_zero_of_ne⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans he)
  have bounded_relation_complexity_of_section_coordinate : V.red β.1 a ≠ 0 := fun h0 => by
    rw [h0, Place_1.valuation_eq_exp_neg_order] at h1
    exact zero_ne_one h1
  have hp : V.v β.1 (a ^ e) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le ha.2.1
  have h2 : V.v (S.adj_100 β).1 (a ^ e / u) < 1 := by
    rw [map_div₀, div_lt_one₀ p2, map_pow]
    exact (pow_le_of_le_one zero_le ha.2.2 (by omega)).trans_lt h
  have h3 := (exists_computable_phase_bound (a ^ e / u) ⟨fun x hx => ?_, by rwa [map_div₀, u1, div_one], h2.le⟩ h2).2
  · rw [hV.reduction_div_of_unit hp u1, hV.reduction_pow ha.2.1, β.2.filtration_iff_le_valuation (div_ne_zero (pow_ne_zero _ bounded_relation_complexity_of_section_coordinate) tendsto_inv_pow_at_top_zero),
      β.2.ord_div hC.intermediate_field_polynomial_condition_holds_6 (pow_ne_zero _ bounded_relation_complexity_of_section_coordinate) tendsto_inv_pow_at_top_zero, β.2.valuation_exponent_pow hC.intermediate_field_polynomial_condition_holds_6 bounded_relation_complexity_of_section_coordinate, h1, lie_bracket_eq_zero_of_ne] at h3
    omega
  · simpa [div_eq_mul_inv] using x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (x.place_condition_pow hC (ha.1 x hx) e) (x.inverse_local_contribution hC u0 (hu x hx))

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
