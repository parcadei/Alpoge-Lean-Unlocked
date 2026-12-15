module
public import P.RingHomIntConstantEq_M41209
public import P.DerivationMvPolynomialAeval_M94312
public import P.IdealMembershipOfRankReindex_M90020
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

theorem exists_cyclotomic_cone (hN : dedekind_fiber.exists_integrally_closed_polynomial_quotient_1) (hN2 : dedekind_fiber.regular_element_in_span_mod_principal)
    (hB : dedekind_fiber.prime_height_ge_two_of_dimension_gap) (h_inj_100 : dedekind_fiber.field_ideal_condition_2) {g M : ℕ} {c : ℝ} (hg : 2 ≤ g)
    (hL : finite_size_condition g c M) (hF : ∀ g' ≤ g, derivation_rank_condition g' M) : ∃ T : FramedConeData g M, T.CyclotomicConeConditions := by
  obtain ⟨hfin, trace_bound_of_entry_bounds, hgr, -, log_height_rat_cast_le_1⟩ := hF g le_rfl
  have h_loc_1568 := ideal_bound_of_finite_bounds hL hF
  obtain ⟨P⟩ := nonempty_weighted_generators hN hfin hgr
  obtain ⟨σ₀, n₂, h_ne_zero_819, hn₂, h₀, h₂', hreg⟩ :=
    P.ideal_membership_of_rank_reindex hN2 h_loc_1568 (WeightedGenerators.prime_fiber_derivation_compatibility hB hg hL hF P)
  exact P.period_evaluation_compatibility_1 h_inj_100 hL.localized_indicator_weight_sub_eq hL.four_divides_size hfin trace_bound_of_entry_bounds log_height_rat_cast_le_1 h_loc_1568 σ₀ n₂ h_ne_zero_819 hn₂ h₀ h₂' hreg

theorem nonempty_framed_cone_data (hN : dedekind_fiber.exists_integrally_closed_polynomial_quotient_1) (hN2 : dedekind_fiber.regular_element_in_span_mod_principal)
    (hB : dedekind_fiber.prime_height_ge_two_of_dimension_gap) (h_inj_100 : dedekind_fiber.field_ideal_condition_2) {g M : ℕ} {c : ℝ} (hg : 2 ≤ g)
    (hL : finite_size_condition g c M) (hF : ∀ g' ≤ g, derivation_rank_condition g' M) : Nonempty (FramedConeData g M) :=
  let ⟨T, _⟩ := exists_cyclotomic_cone hN hN2 hB h_inj_100 hg hL hF
  ⟨T⟩

theorem polynomial_family_of_matrix_conditions (hN : dedekind_fiber.exists_integrally_closed_polynomial_quotient_1) (hN2 : dedekind_fiber.regular_element_in_span_mod_principal)
    (hB : dedekind_fiber.prime_height_ge_two_of_dimension_gap) (h_inj_100 : dedekind_fiber.field_ideal_condition_2) (hr : complex_matrix_condition) (hf : eventual_level_conditions_at_multiples_of_four) :
    nonempty_framed_cone_data_for_large_levels := by
  intro g hg
  obtain ⟨c, M₁, hL⟩ := eventually_finite_size_of_matrix_condition hr g
  choose M₂ hM₂ using hf
  refine ⟨max M₁ ((Finset.range (g + 1)).sup M₂), fun M hM hle h4 => ?_⟩
  refine nonempty_framed_cone_data hN hN2 hB h_inj_100 hg (hL M (le_trans (le_max_left _ _) hle) hM h4)
    fun g' hg' => hM₂ g' M hM ?_ h4
  exact le_trans (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hg'))) (le_trans (le_max_right _ _) hle)

end w_arith.AbelianHeights_1
