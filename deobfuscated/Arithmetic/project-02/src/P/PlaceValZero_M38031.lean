import P.PolynomialParameterBoundOfPowLe_M82316
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module
open scoped NNReal Classical

private theorem place_val_zero {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (cl : Bou_101)
    (P : Place_1 k F) : P.val 0 = 0 := (P.place_val_eq_zero_iff cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem ne_zero_of_place_value_ne_zero {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    {P : Place_1 k F} {a : F} (h : P.valuation_pow_degree_le_of_total_degree_le a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_eq_exp_neg_order

theorem szpiro_conjecture_condition_holds_1 : szpiro_conjecture_condition := by
  intro cl hK hC hS h_arg_1830 _ hL L Ω F _ _ _ _ _ _ b S V hb hV X B f β hT hβ
  have K := hK L Ω F b S V hb hV
  have ScaledLaurentMonomialData := hC L Ω F b S V hb hV f hT.full
  obtain ⟨a, exists_bounded_automorphy_factor_1, huniq⟩ := h_arg_1830 L Ω F b S V hb hV X B f β hT hβ
  obtain ⟨residue_matrix_finset_property, hsum⟩ := hL L Ω F b S V hb hV X B f β a hT hβ exists_bounded_automorphy_factor_1 huniq
  have ht : X.x - algebraMap Ω F a ≠ 0 := fun h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  obtain ⟨T, mem⟩ : ∃ T : Finset S.monodromy_comparison_condition, ∀ γ, γ ∈ T ↔ V.ReciprocalAffineCharts Ω f β γ := ⟨_, fun γ => (ScaledLaurentMonomialData.fin β).mem_toFinset⟩
  have hnb : V.o097893 Ω f β = T.card := by
    rw [ResidueValuationFamily.o097893, ← Set.ncard_coe_finset]
    congr 1
    exact Set.ext fun γ => (mem γ).symm
  have slope : ∀ g, g ≠ 0 → ∑ᶠ (x) (_ : V.SubspaceDivisorData b f β x), x.valuation_pow_degree_le_of_total_degree_le g = ∑ γ ∈ T, V.height_estimate_of_quartic_duplication Ω γ g := fun g hg => by
    rw [hS L Ω F b S V hb hV f β g hT.full hβ hg, finsum_eq_sum_filter _ _ T fun y h _ => (mem y).2 h,
      Finset.filter_true_of_mem fun y hy => (mem y).1 hy]
  have h_mem_2083 : β ∈ T := (mem β).2 (reciprocal_charts_of_equivariant_map V hβ)
  have hpos : 0 < T.card := Finset.card_pos.2 ⟨β, h_mem_2083⟩
  have none : {y | V.SubspaceDivisorData b f β y ∧ y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap Ω F a) ≠ 0}.ncard = 0 →
      (∀ y, V.SubspaceDivisorData b f β y → y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap Ω F a) = 0) ∧ ∑ γ ∈ T, V.height_estimate_of_quartic_duplication Ω γ (X.x - algebraMap Ω F a) = 0 := by
    intro h
    rw [Set.ncard_eq_zero (exists_scalar_iterate cl _ ht), Set.eq_empty_iff_forall_notMem] at h
    have h' : ∀ y, V.SubspaceDivisorData b f β y → y.valuation_pow_degree_le_of_total_degree_le (X.x - algebraMap Ω F a) = 0 := fun y hy => by
      by_contra h0
      exact h y ⟨hy, h0⟩
    refine ⟨h', ?_⟩
    rw [← slope _ ht, finsum_eq_sum_filter _ _ ∅ fun y h h0 => absurd (h' y h) h0]
    simp
  have single : T.card = 1 → T = {β} := fun h => by
    obtain ⟨γ, rfl⟩ := Finset.card_eq_one.1 h
    rw [Finset.mem_singleton.1 h_mem_2083]
  rw [hsum, hnb]
  constructor
  · by_contra h
    have := (none (by omega)).2
    rw [single (by omega), Finset.sum_singleton] at this
    exact exists_bounded_automorphy_factor_1 β (reciprocal_charts_of_equivariant_map V hβ) this
  intro h
  by_cases h1 : T.card = 1
  · exact Or.inl fun γ hγ => by simpa [single h1] using (mem γ).2 hγ
  obtain ⟨h_loc_11950, house_zero_2⟩ := none (by omega)
  obtain ⟨β', eva_108, rfl⟩ : ∃ β', β' ≠ β ∧ T = {β, β'} := by
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (by omega : T.card = 2)
    rcases Finset.mem_insert.1 h_mem_2083 with rfl | h
    · exact ⟨y, hxy.symm, rfl⟩
    · obtain rfl := Finset.mem_singleton.1 h
      exact ⟨x, hxy, Finset.pair_comm _ _⟩
  have g1 := reciprocal_charts_of_equivariant_map (Ω := Ω) V hβ
  have g2 := (mem β').1 (by simp)
  rw [Finset.sum_pair eva_108.symm] at house_zero_2
  refine Or.inr ⟨β', eva_108, fun γ => by rw [← mem]; simp, ?_, a, h_loc_11950, fun heq => ?_⟩
  · rw [residue_matrix_finset_property β g1, residue_matrix_finset_property β' g2]
    omega
  obtain ⟨c, hc⟩ := K.scale β.1 _ ht
  have hc' : V.v β'.1 (c • (X.x - algebraMap Ω F a)) = 1 := by rw [K.smul, ← heq, ← K.smul, hc]
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have key : ∀ γ : S.monodromy_comparison_condition, V.v γ.1 (c • (X.x - algebraMap Ω F a)) = 1 → V.height_estimate_of_quartic_duplication Ω γ (X.x - algebraMap Ω F a) ≠ 0 →
      c • (X.x - algebraMap Ω F a) - 1 ≠ 0 ∧
        V.height_estimate_of_quartic_duplication Ω γ (c • (X.x - algebraMap Ω F a) - 1) = min (V.height_estimate_of_quartic_duplication Ω γ (X.x - algebraMap Ω F a)) 0 := by
    intro γ h hs
    rw [K.eq_dehomogenization_of_homogeneous_iff γ _ c h] at hs ⊢
    have e := K.sub γ.1 _ 1 h.le (by simp)
    rw [K.one] at e
    have h0 : V.red γ.1 (c • (X.x - algebraMap Ω F a) - 1) ≠ 0 := fun h0 => by
      rw [sub_eq_zero.1 (e.symm.trans h0)] at hs
      exact hs (γ.2.neighborhood_condition_prod cl.intermediate_field_polynomial_condition_holds_6)
    have h1 := (hV.valuation_eq_one_iff_red_ne_zero (hV.valuation_sub_le_one h.le (by simp))).2 h0
    refine ⟨fun h => by simp [h] at h1, ?_⟩
    rw [K.eq_dehomogenization_of_homogeneous_iff γ _ 1 (by rwa [one_smul]), one_smul, e, sub_eq_add_neg,
      γ.2.valuation_add_ge_min cl (ne_zero_of_place_value_ne_zero hs) (by simp) (by rwa [γ.2.order_neg_one cl.intermediate_field_polynomial_condition_holds_6]),
      γ.2.order_neg_one cl.intermediate_field_polynomial_condition_holds_6]
  obtain ⟨com_109, shifted_commutator_sandwich_eq_zero⟩ := key β hc (exists_bounded_automorphy_factor_1 β g1)
  have mul_106 := (key β' hc' (exists_bounded_automorphy_factor_1 β' g2)).2
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := fiber_bound_nonneg cl (V.SubspaceDivisorData b f β) com_109 fun y hy => y.local_bound_sub cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1
    (Or.inr (by rw [Algebra.smul_def, y.valuation_mul_constant cl.intermediate_field_polynomial_condition_holds_6 cl.field_algebra_condition hc0, h_loc_11950 y hy]))
    (Or.inr (y.neighborhood_condition_prod cl.intermediate_field_polynomial_condition_holds_6).ge)
  rw [slope _ com_109, Finset.sum_pair eva_108.symm, shifted_commutator_sandwich_eq_zero, mul_106] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have := exists_bounded_automorphy_factor_1 β g1
  omega

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
