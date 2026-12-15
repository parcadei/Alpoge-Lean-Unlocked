import P.ExistsProfileSystem_M27596
noncomputable section
namespace w_arith.EffectiveForm_1.FiniteGenerators
open IntermediateFieldIndependence_2
set_option linter.unusedSectionVars false

theorem finsum_places_eq_sum {K : Type} [Field K] [Algebra ℂ K] {f : K} {m : ℕ} (Qs : Fin m → Place_1 ℂ K)
    (hinj : ∀ i j, Qs i = Qs j → i = j) (hz : ∀ P, P.finrank_le_sum_local_contributions 1 f ↔ ∃ i, Qs i = P) (ψ : Place_1 ℂ K → ℂ) :
    ∑ᶠ (y) (_ : y.finrank_le_sum_local_contributions 1 f), ψ y = ∑ i, ψ (Qs i) := by
  have hS : {y : Place_1 ℂ K | y.finrank_le_sum_local_contributions 1 f} = Set.range Qs := Set.ext hz
  have hi : Function.Injective Qs := by
    intro i j h
    exact hinj i j h
  calc ∑ᶠ (y) (_ : y.finrank_le_sum_local_contributions 1 f), ψ y = ∑ᶠ y ∈ {y : Place_1 ℂ K | y.finrank_le_sum_local_contributions 1 f}, ψ y := rfl
    _ = ∑ᶠ y ∈ Set.range Qs, ψ y := by rw [hS]
    _ = ∑ᶠ i, ψ (Qs i) := finsum_mem_range hi
    _ = ∑ i, ψ (Qs i) := finsum_eq_sum_of_fintype _

theorem place_condition_iff_finite_family (pl : intermediate_field_polynomial_condition_8) {K : Type} [Field K] [Algebra ℂ K] [IsCurveFunctionField ℂ K] {f : K} {e : ℕ}
    (hf : f ≠ 0) (he : frobenius_filtration_independence_bound ℂ f ≤ e) (ψ : Place_1 ℂ K → ℂ) (a : ℂ) :
    a = ∑ᶠ (y) (_ : y.finrank_le_sum_local_contributions 1 f), ψ y ↔ ∃ m ≤ e, ∃ Qs : Fin m → Place_1 ℂ K,
      (∀ i j, Qs i = Qs j → i = j) ∧ (∀ P, P.finrank_le_sum_local_contributions 1 f ↔ ∃ i, Qs i = P) ∧ a = ∑ i, ψ (Qs i) := by
  constructor
  · rintro rfl
    obtain ⟨hfin, hcard, -⟩ := (pl ℂ K).zeros f hf
    have hz : ∀ P, P.finrank_le_sum_local_contributions 1 f ↔ ∃ i, (hfin.toFinset.equivFin.symm i : Place_1 ℂ K) = P := by
      intro P
      constructor
      · intro hP
        exact ⟨hfin.toFinset.equivFin ⟨P, hfin.mem_toFinset.2 hP⟩, by simp⟩
      · rintro ⟨i, rfl⟩
        exact hfin.mem_toFinset.1 (hfin.toFinset.equivFin.symm i).2
    have hinj : ∀ i j, (hfin.toFinset.equivFin.symm i : Place_1 ℂ K) = hfin.toFinset.equivFin.symm j →
        i = j := fun i j h => hfin.toFinset.equivFin.symm.injective (Subtype.ext h)
    have hm : hfin.toFinset.card ≤ e := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard.trans he
    exact ⟨_, hm, _, hinj, hz, finsum_places_eq_sum _ hinj hz ψ⟩
  · rintro ⟨m, -, Qs, hinj, hz, rfl⟩
    exact (finsum_places_eq_sum Qs hinj hz ψ).symm

variable {Γ : AnalyticLocalSection} {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates} {φ : ∀ π x, (C π x).K}

theorem frobenius_filtration_bound_of_section (L : Bou_101) (dl : PredicateClosureAxioms) (pl : intermediate_field_polynomial_condition_8) (fd : submodule_model_field_polynomial_condition) (kl : TranscendentalParameterRules)
    (pb : PlacePredicateRules) {e : Γ.P → ℕ} (hc : TranscendentalParameter Γ C) (cartan_sum_bracket_generators : SublatticeShiftAndTailConditions e) (hφ : compatible_field_section Γ C φ) :
    matrix_abs_value Γ fun π x => frobenius_filtration_independence_bound ℂ (φ π x) ≤ e π := by
  refine matrix_abs_value.congr ?_ fun π x => (pl ℂ (C π x).K).list (φ π x) (e π)
  refine pb.ex (W := fun π => Fin (e π)) hc (subgroup_growth_condition.fin cartan_sum_bracket_generators) fun Γ' ρ Qs hQs => ?_
  refine matrix_bound_of_family_compatible dl pb (hc.pull ρ) fun Γ'' ρ' P hP => ?_
  refine dl.exists_block_witness (subgroup_growth_condition.fin (cartan_sum_bracket_generators.comp (ρ'.trans ρ).inertia_action_of_finite_order)).adjoin_descent fun h_arg_12648 h_loc_2488 A => ?_
  refine dl.and (dl.hom_bound (subgroup_growth_condition.fin (cartan_sum_bracket_generators.comp ((h_loc_2488.trans ρ').trans ρ).inertia_action_of_finite_order)) fun h_arg_759 h_loc_8961 i =>
    dl.imp (dl.pure _) (compatible_places_matrix_bound fd dl kl pb ((hc.pull ρ).pull ((h_loc_8961.trans h_loc_2488).trans ρ'))
      (hQs.pullback_of_parameter_condition ((h_loc_8961.trans h_loc_2488).trans ρ') i) (hP.pull (h_loc_8961.trans h_loc_2488)))) ?_
  exact compatible_section_order_condition L dl fd kl pb ((hc.pull ρ).pull (h_loc_2488.trans ρ'))
    (SublatticeShiftAndTailConditions.bounded_sum_absolute_value_neg (SublatticeShiftAndTailConditions.bounded_sum_int_cast (SublatticeShiftAndTailConditions.hei_100 (cartan_sum_bracket_generators.comp ((h_loc_2488.trans ρ').trans ρ).inertia_action_of_finite_order)
      fun π => (Finset.card_le_univ _).trans_eq (Fintype.card_fin _))))
    (hP.pull h_loc_2488) ((hφ.pull ρ).pull (h_loc_2488.trans ρ'))

theorem compatible_section_of_interpolation (L : Bou_101) (dl : PredicateClosureAxioms) (tendsto_coeff_sum_smul : AnalyticGraphCriterion) (pl : intermediate_field_polynomial_condition_8) (fd : submodule_model_field_polynomial_condition)
    (kl : TranscendentalParameterRules) (pb : PlacePredicateRules) {ψ : ∀ π x, Place_1 ℂ (C π x).K → ℂ} (hc : TranscendentalParameter Γ C) (hφ : compatible_field_section Γ C φ)
    (h0 : ∀ π x, φ π x ≠ 0)
    (hψ : ∀ (Γ' : AnalyticLocalSection) (ρ : Hom Γ' Γ) Q, place_family_compatible Γ' (ρ.transcendental_second_coordinate C) Q →
      scalar_family_condition Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) :
    scalar_family_condition Γ fun π x => ∑ᶠ (y : Place_1 ℂ (C π x).K) (_ : y.finrank_le_sum_local_contributions 1 (φ π x)), ψ π x y := by
  obtain ⟨e, cartan_sum_bracket_generators, he⟩ := hφ.1
  refine tendsto_coeff_sum_smul.graph fun Γ' ρ a ha => ?_
  refine matrix_abs_value.congr ?_ fun π x => place_condition_iff_finite_family pl (h0 _ _) (he _ _) _ (a π x)
  refine dl.exists_fin_indexed_witness (cartan_sum_bracket_generators.comp ρ.inertia_action_of_finite_order) fun h_arg_5350 rho_eq_of_mem_level_two m tm => ?_
  have nor_101 := hc.pull (rho_eq_of_mem_level_two.trans ρ)
  refine pb.ex (W := fun π => Fin (m π)) nor_101 (subgroup_growth_condition.fin tm) fun h_arg_12648 h_loc_2488 Qs hQs => ?_
  have hc3 := nor_101.pull h_loc_2488
  refine dl.and ?_ (dl.and ?_ ?_)
  · refine dl.hom_bound (subgroup_growth_condition.fin (tm.comp h_loc_2488.inertia_action_of_finite_order)) fun h_arg_759 h_loc_8961 i => ?_
    refine dl.hom_bound (subgroup_growth_condition.fin (tm.comp (h_loc_8961.trans h_loc_2488).inertia_action_of_finite_order)) fun h_arg_3507 h_le_94 j => ?_
    exact dl.imp (compatible_places_matrix_bound fd dl kl pb (hc3.pull (h_le_94.trans h_loc_8961)) (hQs.pullback_of_parameter_condition (h_le_94.trans h_loc_8961) fun π => i (h_le_94.par π))
      (hQs.pullback_of_parameter_condition (h_le_94.trans h_loc_8961) j)) (dl.pure _)
  · refine matrix_bound_of_family_compatible dl pb hc3 fun h_arg_759 h_loc_8961 P hP => ?_
    exact dl.iff (pb.zero (hc3.pull h_loc_8961) hP ((hφ.pull (rho_eq_of_mem_level_two.trans ρ)).pull (h_loc_8961.trans h_loc_2488)))
      (dl.exists_block_witness (subgroup_growth_condition.fin (tm.comp (h_loc_8961.trans h_loc_2488).inertia_action_of_finite_order)) fun h_arg_3507 h_le_94 i =>
        compatible_places_matrix_bound fd dl kl pb (hc3.pull (h_le_94.trans h_loc_8961)) (hQs.pullback_of_parameter_condition (h_le_94.trans h_loc_8961) i) (hP.pull h_le_94))
  · exact tendsto_coeff_sum_smul.eq (ha.pull (h_loc_2488.trans rho_eq_of_mem_level_two))
      (tendsto_coeff_sum_smul.sum (SublatticeShiftAndTailConditions.hei_100 (tm.comp h_loc_2488.inertia_action_of_finite_order) fun π => (Finset.card_univ.trans (Fintype.card_fin _)).le)
        fun h_arg_759 h_loc_8961 i _ => hψ h_arg_759 (((h_loc_8961.trans h_loc_2488).trans rho_eq_of_mem_level_two).trans ρ) _ (hQs.pullback_of_parameter_condition h_loc_8961 i))

end w_arith.EffectiveForm_1.FiniteGenerators
