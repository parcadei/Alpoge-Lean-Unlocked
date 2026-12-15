import P.PolynomialParameterBoundOfPowLe_M82316

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}
  {S : FiniteFieldFamily L} {V : ResidueValuationFamily F S} {β : S.monodromy_comparison_condition}

theorem padic_polynomial_condition_of_small (hV : CompatibleValuationReductions b V) {a : F} (h : V.v β.1 a < 1) : V.padic_matrix_polynomial_condition β a :=
  ⟨h.le, Or.inl ((hV.ad_mul_vec_eq_zero_map _ _ h.le).2 h)⟩

theorem equivariant_domain_map_of_padic_condition {a : F} (h : V.padic_matrix_polynomial_condition β a) : V.EquivariantDomainMap a β := β.2.place_order_antitone (by norm_num) h.2

theorem pullback_place_iff (hC : Bou_101) {a : F} : V.padic_matrix_polynomial_condition β a ↔ V.v β.1 a ≤ 1 ∧ V.EquivariantDomainMap a β ∧ V.ev β a = 0 :=
  ⟨fun h => ⟨h.1, equivariant_domain_map_of_padic_condition h, (β.2.place_val_eq_zero_iff hC (equivariant_domain_map_of_padic_condition h)).2 h.2⟩,
    fun h => ⟨h.1, (β.2.place_val_eq_zero_iff hC h.2.1).1 h.2.2⟩⟩

theorem padic_polynomial_condition_add (hC : Bou_101) (hV : CompatibleValuationReductions b V) {a a' : F} (h : V.padic_matrix_polynomial_condition β a) (h' : V.padic_matrix_polynomial_condition β a') :
    V.padic_matrix_polynomial_condition β (a + a') :=
  ⟨hV.valuation_add_le_one_1 h.1 h'.1, by rw [hV.residue_reduction_add _ _ _ h.1 h'.1]; exact hC.to_add_valuation_1 _ _ _ _ _ _ h.2 h'.2⟩

theorem padic_polynomial_condition_sub (hC : Bou_101) (hV : CompatibleValuationReductions b V) {a a' : F} (h : V.padic_matrix_polynomial_condition β a) (h' : V.padic_matrix_polynomial_condition β a') :
    V.padic_matrix_polynomial_condition β (a - a') :=
  ⟨hV.valuation_sub_le_one h.1 h'.1, by rw [hV.red_sub h.1 h'.1]; exact β.2.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 h.2 h'.2⟩

theorem padic_condition_mul (hC : Bou_101) (hV : CompatibleValuationReductions b V) {a a' : F} (h : V.padic_matrix_polynomial_condition β a) (h1 : V.v β.1 a' ≤ 1)
    (h2 : V.EquivariantDomainMap a' β) : V.padic_matrix_polynomial_condition β (a * a') :=
  ⟨hV.valuation_mul_le_one_1 h.1 h1, by rw [hV.reduce_prime_pow_mul _ _ _ h.1 h1]; simpa using β.2.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 h.2 h2⟩

theorem integral_constant_compatibility (hC : Bou_101) (hb : AlgebraicallyClosedValuedExtension L b) (hV : CompatibleValuationReductions b V) {c : Ω} (hc : b c ≤ 1) :
    V.v β.1 (algebraMap Ω F c) ≤ 1 ∧ V.EquivariantDomainMap (algebraMap Ω F c) β := by
  obtain ⟨l, hl⟩ := hb.residue c hc
  refine ⟨by rwa [hV.ext], ?_⟩
  unfold ResidueValuationFamily.EquivariantDomainMap
  rw [hV.reduction_eq_of_close (hb.pol_103 l) hl]
  exact β.2.constant_regular_at_place hC.field_algebra_condition l

theorem equivariant_domain_closed_under_addition (hC : Bou_101) (hV : CompatibleValuationReductions b V) {a a' : F} (h : V.v β.1 a ≤ 1 ∧ V.EquivariantDomainMap a β)
    (h' : V.v β.1 a' ≤ 1 ∧ V.EquivariantDomainMap a' β) : V.v β.1 (a + a') ≤ 1 ∧ V.EquivariantDomainMap (a + a') β :=
  ⟨hV.valuation_add_le_one_1 h.1 h'.1, by
    unfold ResidueValuationFamily.EquivariantDomainMap; rw [hV.residue_reduction_add _ _ _ h.1 h'.1]; exact hC.to_add_valuation_1 _ _ _ _ _ _ h.2 h'.2⟩

theorem domain_mul (hC : Bou_101) (hV : CompatibleValuationReductions b V) {a a' : F} (h : V.v β.1 a ≤ 1 ∧ V.EquivariantDomainMap a β)
    (h' : V.v β.1 a' ≤ 1 ∧ V.EquivariantDomainMap a' β) : V.v β.1 (a * a') ≤ 1 ∧ V.EquivariantDomainMap (a * a') β :=
  ⟨hV.valuation_mul_le_one_1 h.1 h'.1, by
    unfold ResidueValuationFamily.EquivariantDomainMap; rw [hV.reduce_prime_pow_mul _ _ _ h.1 h'.1]; simpa using β.2.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 h.2 h'.2⟩

theorem padic_condition_iff_valuation_lt_one (hC : Bou_101) (hb : AlgebraicallyClosedValuedExtension L b) (hV : CompatibleValuationReductions b V) {c : Ω} :
    V.padic_matrix_polynomial_condition β (algebraMap Ω F c) ↔ b c < 1 := by
  refine ⟨fun h => ?_, fun h => padic_polynomial_condition_of_small hV (by rwa [hV.ext])⟩
  obtain ⟨l, hl⟩ := hb.residue c (by simpa [hV.ext] using h.1)
  have h2 := h.2
  rw [hV.reduction_eq_of_close (hb.pol_103 l) hl] at h2
  simpa [β.2.constant_eq_zero_of_vanishing hC.field_algebra_condition h2] using hl

theorem not_padic_condition_one (hC : Bou_101) (hb : AlgebraicallyClosedValuedExtension L b) (hV : CompatibleValuationReductions b V) : ¬V.padic_matrix_polynomial_condition β 1 := by
  simpa using (padic_condition_iff_valuation_lt_one (β := β) (c := 1) hC hb hV).not

theorem equivariant_domain_inv (hC : Bou_101) (hV : CompatibleValuationReductions b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.EquivariantDomainMap a β) (h' : ¬V.padic_matrix_polynomial_condition β a) :
    a ≠ 0 ∧ V.v β.1 a = 1 ∧ V.v β.1 a⁻¹ ≤ 1 ∧ V.EquivariantDomainMap a⁻¹ β := by
  have h1 : V.v β.1 a = 1 := le_antisymm h.1 (not_lt.1 fun hh => h' (padic_polynomial_condition_of_small hV hh))
  have h0 : V.red β.1 a ≠ 0 := (hV.valuation_eq_one_iff_red_ne_zero h.1).1 h1
  refine ⟨by rintro rfl; simp at h1, h1, by simp [h1], ?_⟩
  unfold ResidueValuationFamily.EquivariantDomainMap
  rw [hV.red_inv_of_valuation_one h1]
  refine β.2.inverse_local_contribution hC h0 ?_
  have h2 := (β.2.filtration_iff_le_valuation h0).1 h.2
  have h3 : ¬(1 ≤ β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 a)) := fun hh => h' ⟨h.1, Or.inr hh⟩
  omega

theorem padic_condition_inv_of_not_equivariant (hC : Bou_101) (hV : CompatibleValuationReductions b V) {a : F} (h : V.v β.1 a = 1) (h' : ¬V.EquivariantDomainMap a β) : V.padic_matrix_polynomial_condition β a⁻¹ := by
  have h0 : V.red β.1 a ≠ 0 := (hV.valuation_eq_one_iff_red_ne_zero h.le).1 h
  refine ⟨by simp [h], Or.inr ?_⟩
  rw [hV.red_inv_of_valuation_one h, β.2.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 h0]
  have : ¬(0 ≤ β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 a)) := fun hh => h' (Or.inr hh)
  omega

theorem evaluation_remainder_condition (hC : Bou_101) (hb : AlgebraicallyClosedValuedExtension L b) (hV : CompatibleValuationReductions b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.EquivariantDomainMap a β) :
    V.padic_matrix_polynomial_condition β (a - algebraic_relation_of_cofinite_specializations Ω (V.ev β a)) := by
  have h1 : V.v β.1 (algebraic_relation_of_cofinite_specializations Ω (V.ev β a) : F) ≤ 1 := by rw [hV.ext]; exact hb.pol_103 _
  refine ⟨hV.valuation_sub_le_one h.1 h1, ?_⟩
  rw [hV.red_sub h.1 h1, hV.map_algebra_map_eq_algebra_map_residue]
  exact β.2.vanishing_order_sub_value hC h.2

theorem padic_condition_iff_residue (hC : Bou_101) (hb : AlgebraicallyClosedValuedExtension L b) (hV : CompatibleValuationReductions b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.EquivariantDomainMap a β)
    (c : Ω) : V.padic_matrix_polynomial_condition β (a - algebraMap Ω F c) ↔ b (c - algebraMap L Ω (V.ev β a)) < 1 := by
  rw [← padic_condition_iff_valuation_lt_one (β := β) hC hb hV, map_sub]
  have h1 := evaluation_remainder_condition hC hb hV h
  exact ⟨fun h2 => by simpa using padic_polynomial_condition_sub hC hV h1 h2, fun h2 => by simpa using padic_polynomial_condition_sub hC hV h1 h2⟩

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
