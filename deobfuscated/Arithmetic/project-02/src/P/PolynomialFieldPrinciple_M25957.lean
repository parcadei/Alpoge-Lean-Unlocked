import P.PolynomialParameterBoundOfPowLe_M82316
import P.PullbackPlaceIff_M33241
import P.ValuationEqExpNegOrder_M32220
import P.OrderSubConstIff_M18351

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem polynomial_field_principle : analytic_growth_of_normal_level_subgroup := by
  intro hC hK h_le_3895 hS hO hB hL L Ω F _ _ _ _ _ _ b S V hb hV f β hn hβ
  have k := hK L Ω F b S V hb hV
  have ch := h_le_3895 L Ω F b S V hb hV f hn.full
  have admissible_polynomial_family_estimate := (hO L Ω F b S V hb hV f hn).2.2
  have go : V.ReciprocalAffineCharts Ω f β (S.adj_100 β) := (admissible_polynomial_family_estimate β _ hβ).2 (Or.inr rfl)
  have slope : ∀ a, a ≠ 0 → ∑ᶠ (x) (_ : V.SubspaceDivisorData b f β x), x.valuation_pow_degree_le_of_total_degree_le a =
      V.height_estimate_of_quartic_duplication Ω β a + if β ∈ S.filtration_data_of_injective_cast then V.height_estimate_of_quartic_duplication Ω (S.adj_100 β) a else 0 := fun a ha => by
    rw [hS L Ω F b S V hb hV f β a hn.full hβ ha, finsum_eq_sum_filter _ _ {β, S.adj_100 β} fun γ h _ => by
      simpa using (admissible_polynomial_family_estimate β γ hβ).1 h, Finset.filter_true_of_mem fun γ h => (admissible_polynomial_family_estimate β γ hβ).2 (by simpa using h)]
    split_ifs with h
    · exact Finset.sum_pair (S.mem_moved_set_iff_1.1 h).symm
    · simp [S.not_mem_iff_fixed.1 h]
  have unit : ∀ s ∈ V.A Ω f, ∀ γ, V.EquivariantDomainMap f γ → V.ev γ s = 1 →
      s ≠ 0 ∧ V.v γ.1 s = 1 ∧ V.v γ.1 s⁻¹ ≤ 1 ∧ V.EquivariantDomainMap s⁻¹ γ := fun s hs γ hγ h =>
    equivariant_domain_inv hC hV ⟨hs.2 _, ch.reg s hs γ hγ⟩ fun hh => one_ne_zero (h.symm.trans ((pullback_place_iff hC).1 hh).2.2)
  refine ⟨by_contra fun h => ?_, fun a ha => ?_, fun y hy => ?_, slope⟩
  · have pos : ∀ γ, V.EquivariantDomainMap f γ → 1 ≤ V.height_estimate_of_quartic_duplication Ω γ (f - algebraic_relation_of_cofinite_specializations Ω (V.ev γ f)) := fun γ hγ => by
      have h1 : V.v γ.1 (f - algebraic_relation_of_cofinite_specializations Ω (V.ev γ f)) = 1 := (ch.pow_dvd_of_mem_sup_span _ _).2.trans (max_eq_left (hb.pol_103 _))
      rw [k.eq_dehomogenization_of_homogeneous_iff γ _ 1 (by rwa [one_smul]), one_smul]
      exact (γ.2.filtration_iff_le_valuation ((hV.valuation_eq_one_iff_red_ne_zero h1.le).1 h1)).1 (evaluation_remainder_condition hC hb hV ⟨ch.self.2 _, hγ⟩).2
    have h1 := slope _ (sub_ne_zero.2 (ch.valuation_section_criterion (algebraMap L Ω (V.ev β f))))
    rw [finsum_eq_sum_filter _ _ ∅ fun x hx _ => absurd ⟨x, hx⟩ h, Finset.filter_empty, Finset.sum_empty] at h1
    have h2 := pos β hβ
    have h3 := pos _ go.2.1
    rw [← go.2.2 f ch.self] at h3
    simp only [algebraic_relation_of_cofinite_specializations] at h2 h3
    split_ifs at h1 <;> omega
  · obtain ⟨s, hs, s1, hsa⟩ := hL L Ω F b S V hb hV f β hn hβ a ha
    have u := unit s hs β hβ s1
    have bounded_relation_complexity_of_section_coordinate : V.EquivariantDomainMap a β := by
      simpa [u.1] using (domain_mul hC hV ⟨u.2.2.1, u.2.2.2⟩ ⟨hsa.2 _, ch.reg _ hsa β hβ⟩).2
    refine ⟨bounded_relation_complexity_of_section_coordinate, fun x hx => ?_⟩
    have e1 : V.ev β (s * a) = V.ev β a := by
      unfold ResidueValuationFamily.ev at s1 ⊢
      rw [hV.reduce_prime_pow_mul _ _ _ (hs.2 _) ha.2.1,
        β.2.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (ch.reg s hs β hβ) bounded_relation_complexity_of_section_coordinate, s1, one_mul]
    have h1 := hx.2.2 s hs
    have h2 := hx.2.2 _ hsa
    rw [e1, x.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (hs.1 x hx.2.1) (ha.1 x hx)] at h2
    have h3 := hb.dir_103 h2
    rw [s1] at h1
    rw [map_mul, (hb.valuation_eq_one_iff_ne_zero h1).2 one_ne_zero, one_mul] at h3
    have h4 : b ((x.val s - algebraMap L Ω 1) * x.val a) < 1 := by
      rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h3
    convert b.map_sub_lt h2 h4 using 2
    rw [map_one]; ring
  · obtain ⟨s, hs, a, ha, s1, -, r1, r2⟩ := hB L Ω F b S V hb hV f β y hn hβ hy
    have u := unit s hs β hβ s1
    have u' := unit s hs _ go.2.1 (go.2.2 s hs ▸ s1)
    refine ⟨a / s, ⟨fun x hx => ?_, by simpa [u.2.1] using ha.2 _, by simpa [u'.2.1] using ha.2 _⟩, ?_, fun h => ?_⟩
    · have h1 := (x.value_ne_zero_iff_order_eq_zero hC u.1 (hs.1 x hx.2.1)).1 fun h => by simpa [h, s1] using hx.2.2 s hs
      simpa [div_eq_mul_inv] using x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (ha.1 x hx.2.1) (x.inverse_local_contribution hC u.1 h1)
    · rw [hV.reduction_div_of_unit (ha.2 _) u.2.1, r1, mul_div_cancel_right₀ _ ((hV.valuation_eq_one_iff_red_ne_zero (hs.2 _)).1 u.2.1)]
    · rw [hV.reduction_div_of_unit (ha.2 _) u'.2.1, r2 h, Algebra.smul_def,
        mul_div_cancel_right₀ _ ((hV.valuation_eq_one_iff_red_ne_zero (hs.2 _)).1 u'.2.1)]

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
