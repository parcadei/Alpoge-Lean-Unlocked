import P.PolynomialParameterBoundOfPowLe_M82316

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {b : Valuation Ω ℝ≥0} {S : FiniteFieldFamily L} {V : ResidueValuationFamily F S} {f : F}

theorem eq_neg_div_of_linear_relation {D E l : L} (h : D ≠ 0 ∨ E ≠ 0) (h0 : D + l * E = 0) :
    l = -D / E := by
  rcases eq_or_ne E 0 with hE | hE
  · subst hE
    simp only [mul_zero, add_zero] at h0
    exact absurd h0 (h.resolve_right (by simp))
  · field_simp
    linear_combination h0

theorem exists_simultaneous_separator (hb : AlgebraicallyClosedValuedExtension L b) (hK : V.IntegralValuationGenerator b f) (P : Finset (S.monodromy_comparison_condition × S.monodromy_comparison_condition))
    (hP : ∀ p ∈ P, V.EquivariantDomainMap f p.1 ∧ V.EquivariantDomainMap f p.2 ∧ ∃ a ∈ V.A Ω f, V.ev p.1 a ≠ V.ev p.2 a) :
    ∃ g ∈ V.A Ω f, ∀ p ∈ P, V.ev p.1 g ≠ V.ev p.2 g := by
  have : CharZero L := hb.char
  obtain ⟨R, hR⟩ := hK.ring
  have hA : ∀ a, a ∈ V.A Ω f ↔ a ∈ R := fun a => by rw [← hR]; rfl
  induction P using Finset.induction_on with
  | empty => exact ⟨0, (hA 0).2 R.zero_mem, by simp⟩
  | insert q P hq ih =>
    obtain ⟨g, hg, h_loc_5630⟩ := ih fun p hp => hP p (Finset.mem_insert_of_mem hp)
    obtain ⟨-, -, a, ha, hqa⟩ := hP q (Finset.mem_insert_self q P)
    obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset ((insert q P).image fun p =>
      -(V.ev p.1 g - V.ev p.2 g) / (V.ev p.1 a - V.ev p.2 a))
    have hc : algebraic_relation_of_cofinite_specializations Ω l ∈ V.A Ω f := hK.const _ (hb.pol_103 l)
    have hla : algebraic_relation_of_cofinite_specializations Ω l * a ∈ V.A Ω f := (hA _).2 (R.mul_mem ((hA _).1 hc) ((hA _).1 ha))
    have exi_115 : ∀ β, V.EquivariantDomainMap f β → V.ev β (g + algebraic_relation_of_cofinite_specializations Ω l * a) = V.ev β g + l * V.ev β a := by
      intro β hβ
      rw [hK.ev_add β hβ g hg _ hla, hK.ev_mul_congr β hβ _ hc a ha, hK.eventually_eq_of_finite β _ l (by simp)]
    refine ⟨g + algebraic_relation_of_cofinite_specializations Ω l * a, (hA _).2 (R.add_mem ((hA _).1 hg) ((hA _).1 hla)), fun p hp => ?_⟩
    obtain ⟨hp1, hp2, -⟩ := hP p hp
    rw [exi_115 _ hp1, exi_115 _ hp2]
    intro h
    have hDE : V.ev p.1 g - V.ev p.2 g ≠ 0 ∨ V.ev p.1 a - V.ev p.2 a ≠ 0 := by
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact Or.inr (sub_ne_zero.2 hqa)
      · exact Or.inl (sub_ne_zero.2 (h_loc_5630 p hp))
    exact hl (Finset.mem_image.2
      ⟨p, hp, (eq_neg_div_of_linear_relation hDE (by linear_combination h)).symm⟩)

theorem valuation_restriction_holds_1 : dedekind_height_of_bounded_interpolation := by
  intro intermediate_field_matrix_2 L Ω F _ _ _ _ _ _ b S V hb hV f B hf hB
  have hK := intermediate_field_matrix_2 L Ω F b S V hb hV f hf
  obtain ⟨g, hg, hsep⟩ := exists_simultaneous_separator hb hK
    ((B ×ˢ B).filter fun p => ¬V.ReciprocalAffineCharts Ω f p.1 p.2) (by
      intro p hp
      obtain ⟨hp, hng⟩ := Finset.mem_filter.1 hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      refine ⟨hB _ h1, hB _ h2, ?_⟩
      by_contra h
      exact hng ⟨hB _ h1, hB _ h2, fun a ha => by_contra fun eva_108 => h ⟨a, ha, eva_108⟩⟩)
  refine ⟨g, hg, fun β hβ β' hβ' h => ?_⟩
  by_contra hng
  exact hsep (β, β') (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hβ, hβ'⟩, hng⟩) h

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
