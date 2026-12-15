import P.Ground_M20203
import P.ExistsPeriodEndomorphism_M49711
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.Local_1

open Module
open scoped NNReal Classical

private theorem polynomial_expression_bound_map_of_monomials {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hR : ValuationActionHypotheses L t) (b : AbsoluteValueExtensionPoint L t) {c : Ω}
    (hc : c ≠ 0) (ξ : Ω) : ∀ᶠ l in Filter.cofinite, b.1 (algebraMap L Ω l * c - ξ) = max (b.1 c) (b.1 ξ) := by
  rcases le_or_gt (b.1 ξ) (b.1 c) with h | h
  · obtain ⟨l₀, h₀⟩ := hR.residue b (ξ / c) (by rw [map_div₀]; exact div_le_one_of_le₀ h zero_le)
    filter_upwards [Filter.eventually_cofinite_ne l₀] with l hl
    have e : algebraMap L Ω l * c - ξ = c * (algebraMap L Ω (l - l₀) - (ξ / c - algebraMap L Ω l₀)) := by
      rw [map_sub]
      field_simp
      ring
    have h1 := b.modular_multiplier_eq_one (sub_ne_zero.2 hl)
    rw [e, map_mul, Valuation.map_sub_eq_of_lt_left _ (h₀.trans_eq h1.symm), h1, mul_one, max_eq_left h]
  · refine Filter.Eventually.of_forall fun l => ?_
    rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right]
    rw [map_mul]
    exact (mul_le_of_le_one_left' (b.valuation_algebra_map_le_one l)).trans_lt h

theorem valued_intermediate_field_bound : specialization_condition := by
  intro G h_loc_21030 hF L Ω F _ _ _ _ _ _ t hB X b S M hM β c hc hmid
  have cl := G.has_100
  have := hB.infinite_of_trivial_reduction
  have ex : ∀ l : L, ∃ x, l ≠ 0 → M.Over x β ∧ x.val (M.par β) = algebraMap L Ω l * c := fun l => by
    by_cases hl : l = 0
    · exact ⟨(cl.algebraic_field_condition_1 Ω F).nonempty.some, fun h => absurd hl h⟩
    · obtain ⟨x, hx, -⟩ := (h_loc_21030 L Ω F t hB X b S M hM β).2.1 (algebraMap L Ω l * c) (by
        unfold AnalyticLocalSection.AdjointInvariantProjector
        rwa [map_mul, b.modular_multiplier_eq_one hl, one_mul])
      exact ⟨x, fun _ => hx⟩
  choose P hP using ex
  refine ⟨P, hP, fun a ha => ?_⟩
  let Num_100 : F → Prop := fun a => a ≠ 0 ∧ ∃ s ≠ 0, ∀ᶠ l in Filter.cofinite, (P l).valuation_pow_degree_le_of_total_degree_le a = 0 ∧ b.1 ((P l).val a) = s
  have mk : ∀ a s, s ≠ 0 → (∀ᶠ l in Filter.cofinite, (P l).finrank_le_sum_local_contributions 0 a ∧ b.1 ((P l).val a) = s) → Num_100 a := by
    intro a s hs h
    have ha : a ≠ 0 := by
      rintro rfl
      obtain ⟨l, h1, h2⟩ := h.exists
      rw [((P l).place_val_eq_zero_iff cl h1).2 (Or.inl rfl), map_zero] at h2
      exact hs h2.symm
    exact ⟨ha, s, hs, h.mono fun l h =>
      ⟨((P l).value_ne_zero_iff_order_eq_zero cl ha h.1).1 fun h0 => hs (by simpa [h0] using h.2.symm),
      h.2⟩⟩
  have mul : ∀ a a', Num_100 a → Num_100 a' → Num_100 (a * a') := by
    rintro a a' ⟨ha, s, hs, h⟩ ⟨ha', s', hs', h'⟩
    refine ⟨mul_ne_zero ha ha', s * s', mul_ne_zero hs hs', ?_⟩
    filter_upwards [h, h'] with l h h'
    rw [cl.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ ha ha', (P l).residue_congr_mul cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31 (Or.inr h.1.ge)
      (Or.inr h'.1.ge), map_mul, h.1, h'.1, h.2, h'.2]
    exact ⟨rfl, rfl⟩
  have pow : ∀ a (n : ℤ), Num_100 a → Num_100 (a ^ n) := by
    rintro a n ⟨ha, s, hs, h⟩
    refine ⟨zpow_ne_zero _ ha, s ^ n, zpow_ne_zero _ hs, h.mono fun l h => ?_⟩
    rw [(P l).valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 ha, (P l).zpow_mem_and_val cl ha h.1, map_zpow₀, h.1, h.2]
    exact ⟨mul_zero _, rfl⟩
  have const : ∀ e : Ω, e ≠ 0 → Num_100 (algebraMap Ω F e) := fun e he => mk _ (b.1 e) (by simpa using he)
    (.of_forall fun l => ⟨(P l).constant_regular_at_place cl.field_algebra_condition e,
      by rw [(P l).constant_mem_and_eval cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31]⟩)
  have line : ∀ ξ, Num_100 (M.par β - algebraMap Ω F ξ) := fun ξ => mk _ (max (b.1 c) (b.1 ξ)) (by simp [hc]) (by
    filter_upwards [polynomial_expression_bound_map_of_monomials (G.valuation_group_data.mean L Ω t hB) b hc ξ, Filter.eventually_cofinite_ne 0] with l h hl
    have h1 := (hM.par β).1.1 _ (hP l hl).1
    have h2 := (P l).constant_regular_at_place cl.field_algebra_condition ξ
    rw [(P l).val_sub_1 cl h1 h2, (hP l hl).2, (P l).constant_mem_and_eval cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31]
    exact ⟨(P l).local_bound_sub cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 h1 h2, h⟩)
  obtain ⟨e, k, m, u, he, -, -, hu, rfl, -⟩ := hF L Ω F t hB X b S M hM β a ha
  rw [Algebra.smul_def]
  refine (mul _ _ (const e he) (mul _ _ (mul _ _ (pow _ _ (by simpa using line 0))
    (Finset.prod_induction _ Num_100 mul (by simpa using const 1 one_ne_zero) fun ξ _ => pow _ _ (line ξ)))
    ⟨hu.local_factor_congruence, 1, one_ne_zero, ?_⟩)).2
  filter_upwards [Filter.eventually_cofinite_ne 0] with l hl
  exact (hu.1 _ (hP l hl).1).imp_right (x_loc_7.valuation_eq_one_of_sub_one_lt_one_3 _)

end w_arith.IntermediateFieldIndependence_2.Local_1
