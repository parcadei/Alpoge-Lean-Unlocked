import P.MemMovedSetIff_M46157
import P.LieWordBoundOfInjectiveSumElim_M54676

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open scoped Classical

theorem global_place_condition_holds : global_place_condition_3 := by
  intro G K hMI h_loc_12429 L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE h_loc_2340 h_arg_5704
  have h_loc_8599 : ∀ e : E, S.adj_100 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have hc : ∀ e : E, c e.1 ≠ 0 := by
    intro e h0
    have := (h_loc_2340 e).inv_product_pos_and_le_inv_mul_pow.2 (hE _ e.2).1
    rw [h0, map_zero] at this
    simp at this
  have m768693 := fun e : E => hMI L Ω F t hB X b S M hM e.1 (c e.1) (C e).m (hc e) (h_loc_2340 e).inv_product_pos_and_le_inv_mul_pow (h_loc_2340 e).mid
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro (i | e) c0
    · exact hM.ext i c0
    · exact (h_loc_2340 e).verts.ext () c0
  · rintro (i | e) (i' | e') h
    · exact congrArg Sum.inl (hM.inj h)
    · exact absurd h.symm ((m768693 e').2.1 i)
    · exact absurd h ((m768693 e).2.1 i')
    · have h2 : M.monodromy_valuation_condition_2 b.1 e'.1 (c e'.1) (C e).m := by
        have := (h_loc_2340 e').mid
        change (C e).m = (C e').m at h
        rw [h]
        exact this
      rcases (m768693 e).2.2.1 e'.1 (c e'.1) (hc e') (h_loc_2340 e').inv_product_pos_and_le_inv_mul_pow h2 with h3 | h3
      · exact congrArg Sum.inr (Subtype.ext h3.symm)
      · exact absurd (h3 ▸ e'.2) (h_loc_8599 e)
  · rintro (i | e)
    · exact hM.residue_reduction_add i
    · exact (h_loc_2340 e).verts.residue_reduction_add ()
  · rintro (i | e)
    · exact hM.reduce_prime_pow_mul i
    · exact (h_loc_2340 e).verts.reduce_prime_pow_mul ()
  · rintro (i | e)
    · exact hM.map_algebra_map_eq_algebra_map_residue i
    · exact (h_loc_2340 e).verts.map_algebra_map_eq_algebra_map_residue ()
  · rintro (i | e)
    · exact hM.ad_mul_vec_eq_zero_map i
    · exact (h_loc_2340 e).verts.ad_mul_vec_eq_zero_map ()
  · rintro (i | e)
    · exact hM.exists_at_valuation i
    · exact (h_loc_2340 e).verts.exists_at_valuation ()
  · rintro (i | e)
    · exact hM.frame i
    · exact (h_loc_2340 e).verts.frame ()
  · intro w hw
    obtain ⟨β, hβ⟩ := hM.centre w hw
    have edge : ∀ e : E, (∀ a ∈ M.Pol_101 e.1, w a ≤ 1) → ∃ β' : I.induced_field_family.monodromy_comparison_condition, ∀ a ∈ (M.section_of_specialization I sp p).Pol_101 β', w a ≤ 1 := by
      intro e he
      obtain ⟨l, hl⟩ := h_loc_12429 L Ω F t hB X b S M hM e.1 (hE _ e.2).1 (c e.1) (C e) (h_loc_2340 e) w hw he
      refine ⟨S.field_ring_property_of_local_comparison C e l, fun a ha => hl a (fun x hx hτ => ha.1 x ((h_arg_5704.cut e l x).2 ⟨hx, hτ⟩)) ha.2.1 ?_ ?_⟩
      · rintro rfl
        have k : I.induced_field_family.adj_100 (S.field_ring_property_of_local_comparison C e none) = S.padic_complex_valuation_partial_deriv C e.1 := by
          show I.adj_100 (S.field_ring_property_of_local_comparison C e none) = S.padic_complex_valuation_partial_deriv C e.1
          rw [← I.head e, I.pointwise_refl_eq_1]
        have := ha.2.2
        rw [k] at this
        exact this
      · rintro rfl
        have k : I.induced_field_family.adj_100 (S.field_ring_property_of_local_comparison C e (some 0)) = S.padic_complex_valuation_partial_deriv C (S.adj_100 e.1) := by
          show I.adj_100 (S.field_ring_property_of_local_comparison C e (some 0)) = S.padic_complex_valuation_partial_deriv C (S.adj_100 e.1)
          rw [← I.tail e, I.pointwise_refl_eq_1]
        have := ha.2.2
        rw [k] at this
        exact this
    by_cases h1 : β ∈ E
    · exact edge ⟨β, h1⟩ hβ
    · by_cases h2 : S.adj_100 β ∈ E
      · exact edge ⟨S.adj_100 β, h2⟩ (by rw [M.atlas_invariant_under_adjoint]; exact hβ)
      · refine ⟨S.padic_complex_valuation_partial_deriv C β, fun a ha => hβ a ⟨fun x hx => ha.1 x ((h_arg_5704.keep β h1 h2 x).2 hx), ha.2.1, ?_⟩⟩
        have k : I.induced_field_family.adj_100 (S.padic_complex_valuation_partial_deriv C β) = S.padic_complex_valuation_partial_deriv C (S.adj_100 β) := I.keep β h1 h2
        have := ha.2.2
        rw [k] at this
        exact this

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
