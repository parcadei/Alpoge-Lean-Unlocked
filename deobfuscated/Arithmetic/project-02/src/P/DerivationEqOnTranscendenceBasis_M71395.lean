import P.MatrixAbsValueOfCompatibleSections_M10602
noncomputable section
namespace w_arith.EffectiveForm_1.DegreeBounds
open IntermediateFieldIndependence_2

def derivation_eq_on_transcendence_basis (g n : ℕ) : ℕ := g + 1 + (n + 1) ^ 2

theorem unique_rank_iff (L : Bou_101) (fd : submodule_model_field_polynomial_condition) (rep : SubmoduleLimitModel) {C : ComplexFieldWithCoordinates} {n g : ℕ} (hn : C.PolynomialGrowthFiltration n)
    (hg : prime_matrix_condition_of_siegel_geometry ℂ C.K ≤ g) (u : C.K) :
    (∃ P : Place_1 ℂ C.K, ∀ Q, Q.finrank_le_sum_local_contributions 1 u ↔ Q = P) ↔ Z u u ∧ ∀ y, C.bounded_aeval_of_common_denominator (derivation_eq_on_transcendence_basis g n) y ≠ 0 →
      Z u (C.bounded_aeval_of_common_denominator (derivation_eq_on_transcendence_basis g n) y) → ¬Z u (C.bounded_aeval_of_common_denominator (derivation_eq_on_transcendence_basis g n) y)⁻¹ ∧
        ∀ a : ℂ, a ≠ 0 → ¬Z u (C.bounded_aeval_of_common_denominator (derivation_eq_on_transcendence_basis g n) y - algebraMap ℂ C.K a) := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨⟨P, (hP P).2 rfl, (hP P).2 rfl⟩, fun y hy ⟨Q, h_loc_16678, hQf⟩ => ⟨?_, ?_⟩⟩
    · rintro ⟨Q', h_arg_14027, h_arg_3196⟩
      have e : Q' = Q := ((hP Q').1 h_arg_14027).trans ((hP Q).1 h_loc_16678).symm
      rw [e] at h_arg_3196
      rw [domain_condition_iff_valuation_le Q hy] at hQf
      rw [domain_condition_iff_valuation_le Q (inv_ne_zero hy), valuation_exponent_inv_3 L Q hy] at h_arg_3196
      omega
    · rintro a ha ⟨Q', h_arg_14027, h_arg_3196⟩
      have e : Q' = Q := ((hP Q').1 h_arg_14027).trans ((hP Q).1 h_loc_16678).symm
      rw [e] at h_arg_3196
      have := local_bound_sub L Q hQf h_arg_3196
      rw [sub_sub_cancel] at this
      exact not_positive_order_of_constant L Q ha this
  · rintro ⟨⟨P, h_loc_14659, -⟩, h⟩
    refine ⟨P, fun Q => ⟨fun hQ => ?_, fun e => e ▸ h_loc_14659⟩⟩
    by_contra eva_108
    obtain ⟨f, hfd, hf⟩ := (fd ℂ C.K).single P
    obtain ⟨y, rfl⟩ := (rep C n hn).2 f (derivation_eq_on_transcendence_basis g n)
      (Nat.add_le_add_right (hfd.trans (Nat.add_le_add_right hg 1)) _)
    have eq_zero_of_rat_mul_integral : C.bounded_aeval_of_common_denominator (derivation_eq_on_transcendence_basis g n) y ≠ 0 := fun h0 => eva_108 ((hf Q).1 (Or.inl h0))
    obtain ⟨h1, h2⟩ := h y eq_zero_of_rat_mul_integral ⟨P, h_loc_14659, (hf P).2 rfl⟩
    have hQf : ¬Q.finrank_le_sum_local_contributions 1 (C.bounded_aeval_of_common_denominator (derivation_eq_on_transcendence_basis g n) y) := fun h' => eva_108 ((hf Q).1 h')
    by_cases h0 : Q.finrank_le_sum_local_contributions 0 (C.bounded_aeval_of_common_denominator (derivation_eq_on_transcendence_basis g n) y)
    · have wed_100 := L.field_extension_condition_31 ℂ C.K Q _ h0
      by_cases ha : Q.val (C.bounded_aeval_of_common_denominator (derivation_eq_on_transcendence_basis g n) y) = 0
      · rw [ha, map_zero, sub_zero] at wed_100
        exact hQf wed_100
      · exact h2 _ ha ⟨Q, hQ, wed_100⟩
    · refine h1 ⟨Q, hQ, Or.inr ?_⟩
      rw [valuation_exponent_inv_3 L Q eq_zero_of_rat_mul_integral]
      rw [domain_condition_iff_valuation_le Q eq_zero_of_rat_mul_integral] at h0
      omega

theorem compatible_section_of_transcendental (L : Bou_101) (dl : PredicateClosureAxioms) (tendsto_coeff_sum_smul : AnalyticGraphCriterion) (fd : submodule_model_field_polynomial_condition) (rep : SubmoduleLimitModel)
    (rel : polynomial_absolute_value_bound) (kl : TranscendentalParameterRules) {Γ : AnalyticLocalSection} {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates} {u : ∀ π x, (C π x).K}
    (hc : TranscendentalParameter Γ C) (hu : compatible_field_section Γ C u) :
    matrix_abs_value Γ fun π x => ∃ P : Place_1 ℂ (C π x).K, ∀ Q, Q.finrank_le_sum_local_contributions 1 (u π x) ↔ Q = P := by
  obtain ⟨n, first_factor_relation_of_product, hn⟩ := hc.1
  obtain ⟨g, tg, hg⟩ := kl.transcendental_place_condition hc
  have packing_degree_bound_1 : SublatticeShiftAndTailConditions fun π => derivation_eq_on_transcendence_basis (g π) (n π) :=
    (tg.add (.const 1)).add ((first_factor_relation_of_product.add (.const 1)).pow (.const 2))
  refine matrix_abs_value.congr ?_ fun π x => unique_rank_iff L fd rep (hn π x) (hg π x) (u π x)
  refine dl.and (matrix_abs_value_of_compatible_sections dl tendsto_coeff_sum_smul rel kl hc hu hu) (dl.polynomial_bound_eq_1 fun Γ' ρ a ha => ?_)
  have hc' := hc.pull ρ
  have hf := kl.el hc' (packing_degree_bound_1.comp ρ.inertia_action_of_finite_order) ha
  refine dl.imp (dl.not (kl.eq hc' hf (kl.zero hc'))) (dl.imp (matrix_abs_value_of_compatible_sections dl tendsto_coeff_sum_smul rel kl hc' (hu.pull ρ) hf)
    (dl.and (dl.not (matrix_abs_value_of_compatible_sections dl tendsto_coeff_sum_smul rel kl hc' (hu.pull ρ) (kl.inv hc' hf)))
      (dl.polynomial_bound_eq_2 fun Γ'' ρ' b hb => ?_)))
  have combined_constant_le := hc'.pull ρ'
  exact dl.imp (tendsto_coeff_sum_smul.ne hb tendsto_coeff_sum_smul.zero) (dl.not (matrix_abs_value_of_compatible_sections dl tendsto_coeff_sum_smul rel kl combined_constant_le ((hu.pull ρ).pull ρ')
    (kl.sub combined_constant_le (hf.pull ρ') (kl.const combined_constant_le hb))))

end w_arith.EffectiveForm_1.DegreeBounds
