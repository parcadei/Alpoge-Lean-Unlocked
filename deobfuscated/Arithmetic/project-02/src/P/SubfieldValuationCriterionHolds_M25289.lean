import P.PolynomialParameterBoundOfPowLe_M82316
import P.PullbackPlaceIff_M33241
import P.ValuationEqExpNegOrder_M32220
import P.OrderSubConstIff_M18351

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem subfield_valuation_criterion_holds : subfield_valuation_criterion := by
  intro hC hK h_le_3895 hB L Ω F _ _ _ _ _ _ b S V hb hV f β hn hβ a ha
  have ch := h_le_3895 L Ω F b S V hb hV f hn.full
  obtain ⟨R, hR⟩ := ch.ring
  let M : Submonoid F :=
    { carrier := {s | s ∈ V.A Ω f ∧ V.ev β s = 1}
      mul_mem' h h' := ⟨hR.le (R.mul_mem (hR.ge h.1) (hR.ge h'.1)),
        by rw [ch.ev_mul_congr β hβ _ h.1 _ h'.1, h.2, h'.2, one_mul]⟩
      one_mem' := ⟨hR.le R.one_mem, by simpa using ch.eventually_eq_of_finite β 1 1 (by simp)⟩ }
  have kill : ∀ x : Place_1 Ω F, x.finrank_le_sum_local_contributions 0 f → ¬V.SubspaceDivisorData b f β x → ∃ s ∈ M, x.finrank_le_sum_local_contributions 1 s := fun x hx h => by
    obtain ⟨g, hg, h1⟩ : ∃ g ∈ V.A Ω f, 1 ≤ b (x.val g - algebraMap L Ω (V.ev β g)) := by
      by_contra hh
      push Not at hh
      exact h ⟨hβ, hx, hh⟩
    set c := x.val g - algebraMap L Ω (V.ev β g) with hc
    have c0 : c ≠ 0 := fun h0 => by simp [h0] at h1
    have ci := ch.const (-c⁻¹) (by rw [Valuation.map_neg, map_inv₀]; exact inv_le_one_of_one_le₀ h1)
    have cm := ch.const _ (hb.pol_103 (-V.ev β g))
    have m1 : g + algebraic_relation_of_cofinite_specializations Ω (-V.ev β g) ∈ V.A Ω f := hR.le (R.add_mem (hR.ge hg) (hR.ge cm))
    have dot_product_singleton_words := hR.le (R.mul_mem (hR.ge m1) (hR.ge ci))
    refine ⟨_, ⟨hR.le (R.add_mem R.one_mem (hR.ge dot_product_singleton_words)), ?_⟩, ?_⟩
    · rw [ch.ev_add β hβ _ M.one_mem.1 _ dot_product_singleton_words, M.one_mem.2, ch.ev_mul_congr β hβ _ m1 _ ci, ch.ev_add β hβ _ hg _ cm,
        ch.eventually_eq_of_finite β _ (-V.ev β g) (by simp), add_neg_cancel, zero_mul, add_zero]
    · have := x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (x.vanishing_order_sub_value hC (hg.1 x hx)) (x.constant_regular_at_place hC.field_algebra_condition (-c⁻¹))
      rw [add_zero] at this
      convert this using 1
      have e : algebraMap Ω F c * (algebraMap Ω F c)⁻¹ = 1 := mul_inv_cancel₀ (by simpa using c0)
      nth_rewrite 1 [hc] at e
      simp only [algebraic_relation_of_cofinite_specializations, map_neg, map_inv₀, map_sub] at e ⊢
      linear_combination -e
  choose! σ hσ hσ' using kill
  obtain ⟨s, hs, -, -, s1, s2, -⟩ := hB L Ω F b S V hb hV f β 0 hn hβ (Or.inl rfl)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i, V.v i (s ^ n * a) ≤ 1 := by
    have : ∀ i, ∃ n : ℕ, V.v i s ^ n * V.v i a ≤ 1 := fun i => by
      by_cases h : V.v i a ≤ 1
      · exact ⟨0, by simpa using h⟩
      · have h0 : 0 < V.v i a := zero_lt_one.trans (not_le.1 h)
        obtain ⟨n, h1⟩ := exists_pow_lt_of_lt_one (inv_pos.2 h0)
          (s2 i (by rintro rfl; exact h ha.2.1) (by rintro rfl; exact h ha.2.2))
        exact ⟨n, (mul_le_mul_left h1.le _).trans (inv_mul_cancel₀ h0.ne').le⟩
    choose n hn using this
    refine ⟨Finset.univ.sup n, fun i => ?_⟩
    rw [map_mul, map_pow]
    exact (mul_le_mul_left (pow_le_pow_of_le_one zero_le (hs.2 i) (Finset.le_sup (Finset.mem_univ i))) _).trans (hn i)
  have fin : {x : Place_1 Ω F | x.finrank_le_sum_local_contributions 0 f ∧ ¬x.finrank_le_sum_local_contributions 0 a}.Finite := by
    by_cases h0 : a = 0
    · simp [h0, Place_1.finrank_le_sum_local_contributions]
    · exact (hC.algebraic_relation Ω F a h0).subset fun x h h1 => h.2 (Or.inr h1.ge)
  have tm : ∀ T ⊆ fin.toFinset, ∏ x ∈ T, σ x ^ (-x.valuation_pow_degree_le_of_total_degree_le a).toNat ∈ M := fun T hT => M.prod_mem fun x hx =>
    M.pow_mem (hσ x (fin.mem_toFinset.1 (hT hx)).1 fun h => (fin.mem_toFinset.1 (hT hx)).2 (ha.1 x h)) _
  have cont_diff_at_smul_fderiv_apply := M.pow_mem (x := s) ⟨hs, s1⟩ n
  have lattice_span_locus_mono := M.mul_mem (tm _ subset_rfl) cont_diff_at_smul_fderiv_apply
  refine ⟨_, lattice_span_locus_mono.1, lattice_span_locus_mono.2, fun x hx => ?_, fun i => mul_assoc _ _ a ▸ hV.valuation_mul_le_one_1 ((tm _ subset_rfl).1.2 i) (hn i)⟩
  by_cases h : x.finrank_le_sum_local_contributions 0 a
  · simpa using x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (lattice_span_locus_mono.1.1 x hx) h
  · rw [← Finset.mul_prod_erase _ _ (fin.mem_toFinset.2 ⟨hx, h⟩)]
    refine x.place_order_antitone ?_ (x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6
      (local_bound_pow hC x (hσ' x hx fun hh => h (ha.1 x hh)) _) ((tm _ (Finset.erase_subset _ _)).1.1 x hx)) (cont_diff_at_smul_fderiv_apply.1.1 x hx))
      (Or.inr le_rfl))
    omega

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
