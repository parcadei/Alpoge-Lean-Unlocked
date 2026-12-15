import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem matrix_valuation_lemma : matrix_row_bound := by
  intro T hb h1 h2 L Ω F _ _ _ _ _ _ t₀ hB X b S M hM P c hP hE hm
  choose C hc using fun e : P => T.valuation_transfer_estimate L Ω F t₀ hB X b S M hM e.1 (hE _ e.2).1 (c e.1) (hm _ e.2)
  obtain ⟨I⟩ := T.reindex_places L Ω F S P C hE
  obtain ⟨sp, p, hs⟩ := T.finite_field_subset_condition_3 L Ω F S P C hE I M
  have a1 := T.valuation_comparison_condition_26 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs
  have hM' : LocalSectionSlopeCondition b.1 (M.section_of_specialization I sp p) := ⟨a1.1, T.valuation_restriction_condition_30 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs,
    T.extended_local_parameter L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs, a1.2⟩
  obtain ⟨g1, g2⟩ := h1 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs hM'
  have block_diagonal_adjoint := fun n => (hb L Ω F t₀ hB X b S M hM n).1
  have inj : ∀ β β', S.padic_complex_valuation_partial_deriv C β = S.padic_complex_valuation_partial_deriv C β' → β = β' := by
    rintro ⟨i, Q⟩ ⟨j, Q'⟩ h
    obtain ⟨h3, h4⟩ := Sigma.mk.inj h
    obtain rfl := Sum.inl.inj h3
    obtain rfl := eq_of_heq h4
    rfl
  refine ⟨I.induced_field_family, M.section_of_specialization I sp p, P.image (S.padic_complex_valuation_partial_deriv C), ⟨T.loc.fill L Ω F t₀ hB X b _ _ hM', ?_, fun β => ?_, ?_⟩,
    fun φ => ?_⟩
  · exact Finset.forall_mem_image.mpr fun β h => (hs.nodes.1 β).mpr (hP.sub h)
  · rcases hs.cases β with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · rw [g1]
      exact hP.gen β
    · obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := hP.gen e.1
      exact ⟨s, s1, s2, h2 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs e l 3 s ((block_diagonal_adjoint 3 s).mp ⟨s1, s2⟩ _) mul_vec_eq_zero_of_det_ne_zero⟩
  · refine Finset.forall_mem_image.mpr fun β h => ?_
    obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := hP.free β h
    refine ⟨s, s1, s2, Finset.forall_mem_image.mpr fun β' h' => ?_⟩
    rw [g1]
    refine (mul_vec_eq_zero_of_det_ne_zero β' h').trans ?_
    by_cases h3 : β' = β
    · exact (if_pos h3).trans (if_pos (congrArg (S.padic_complex_valuation_partial_deriv C) h3)).symm
    · exact (if_neg h3).trans (if_neg (mt (inj _ _) h3)).symm
  · rw [exists_scaled_chart_comparison]
    refine and_congr_right fun h => Finset.forall_mem_image.trans (forall₂_congr fun β hβ => ?_)
    rw [g1]
    exact g2 ⟨β, hβ⟩ _ ((block_diagonal_adjoint 2 φ).mp h β)

end w_arith.ValuedFieldExtensions_5.Loc
