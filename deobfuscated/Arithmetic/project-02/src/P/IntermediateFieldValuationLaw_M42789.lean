import P.PolynomialParameterBoundOfPowLe_M82316
import P.PullbackPlaceIff_M33241
import P.ValuationEqExpNegOrder_M32220
import P.OrderSubConstIff_M18351

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem intermediate_field_valuation_law : valued_extension_condition_4 := by
  intro hC hG hK h_le_3895 L Ω F _ _ _ _ _ _ b S V hb hV f l hf
  have k := hK L Ω F b S V hb hV
  have ch := h_le_3895 L Ω F b S V hb hV f hf
  have sh : ∀ w, IntegralValuationPresentation b w (f - algebraic_relation_of_cofinite_specializations Ω l) ↔ IntegralValuationPresentation b w f := fun w =>
    ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.2.2 1 _ (by simp) (hb.pol_103 l), fun h => by
      simpa [sub_eq_add_neg] using ((hG L Ω F b hb w _).2 h).2.2.2 1 _ (by simp) (hb.pol_103 (-l))⟩
  have hf' : is_valid_search_procedure b V.v (f - algebraic_relation_of_cofinite_specializations Ω l)⁻¹ := fun w => by
    rw [← hf w, ← sh]
    exact ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.1, fun h => ((hG L Ω F b hb w _).2 h).2.1⟩
  have ch' := h_le_3895 L Ω F b S V hb hV _ hf'
  have u1 : ∀ i, V.v i (f - algebraic_relation_of_cofinite_specializations Ω l) = 1 := fun i => ((hG L Ω F b hb _ _).2 ((sh _).2 (ch.pow_dvd_of_mem_sup_span i))).1
  have r1 : ∀ i, V.red i (f - algebraic_relation_of_cofinite_specializations Ω l) = V.red i f - algebraMap L _ l := fun i => by
    rw [hV.red_sub (ch.self.2 i) (by rw [hV.ext]; exact hb.pol_103 l), hV.map_algebra_map_eq_algebra_map_residue]
  have tendsto_inv_pow_at_top_zero : ∀ i, V.red i f - algebraMap L _ l ≠ 0 := fun i => sub_ne_zero.2 (((k.pow_dvd_of_mem_sup_span i f).1 (ch.pow_dvd_of_mem_sup_span i)).2 l)
  have p1 : ∀ β, V.EquivariantDomainMap (f - algebraic_relation_of_cofinite_specializations Ω l)⁻¹ β ↔ ¬(V.EquivariantDomainMap f β ∧ V.ev β f = l) := fun β => by
    unfold ResidueValuationFamily.EquivariantDomainMap ResidueValuationFamily.ev
    rw [hV.red_inv_of_valuation_one (u1 _), r1, ← order_sub_const_iff hC, ← not_regular_inv_iff_vanishing hC _ (tendsto_inv_pow_at_top_zero _), not_not]
  refine ⟨hf', fun β => ⟨p1 β, ?_⟩, fun β β' h hl => ?_⟩
  · unfold ResidueValuationFamily.EquivariantDomainMap ResidueValuationFamily.ev
    rw [← order_sub_const_iff hC, map_zero, sub_zero, hV.red_inv_of_valuation_one (u1 _), r1, ← not_regular_inv_iff_vanishing hC _ (inv_ne_zero (tendsto_inv_pow_at_top_zero _)), inv_inv,
      regular_sub_constant_iff hC]
  · have hl' : V.ev β' f ≠ l := h.2.2 f ch.self ▸ hl
    refine ⟨(p1 β).2 fun hh => hl hh.2, (p1 β').2 fun hh => hl' hh.2, fun a ha => ?_⟩
    obtain ⟨n, hn⟩ := regular_mul_pow hC (sub_ne_zero.2 (ch.valuation_section_criterion _)) ha.1
    have hp : ∀ i, V.v i ((f - algebraic_relation_of_cofinite_specializations Ω l) ^ n) ≤ 1 := fun i => by simp [u1]
    have e : ∀ γ, V.EquivariantDomainMap f γ → V.ev γ f ≠ l → V.ev γ (a * (f - algebraic_relation_of_cofinite_specializations Ω l) ^ n) = V.ev γ a * (V.ev γ f - l) ^ n :=
      fun γ h1 h2 => by
        have h3 := (regular_sub_constant_iff hC γ.2 _ l).2 h1
        unfold ResidueValuationFamily.ev
        rw [hV.reduce_prime_pow_mul _ _ _ (ha.2 _) (hp _), hV.reduction_pow (u1 _).le, r1, γ.2.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition
          hC.field_extension_condition_31 (ch'.reg a ha γ ((p1 γ).2 fun hh => h2 hh.2)) (γ.2.place_condition_pow hC h3 n), γ.2.valuation_bound_of_curve_expansion hC h3,
          γ.2.val_sub_1 hC h1 (γ.2.constant_regular_at_place hC.field_algebra_condition l), γ.2.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]
    have := h.2.2 _ ⟨fun x hx => hn x ((regular_sub_constant_iff hC x f _).2 hx), fun i => hV.valuation_mul_le_one_1 (ha.2 i) (hp i)⟩
    rw [e β h.1 hl, e β' h.2.1 hl', h.2.2 f ch.self] at this
    exact mul_right_cancel₀ (pow_ne_zero _ (sub_ne_zero.2 hl')) this

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
