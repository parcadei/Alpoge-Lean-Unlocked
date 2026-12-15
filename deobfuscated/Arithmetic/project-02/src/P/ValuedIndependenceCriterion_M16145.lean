import P.EquivariantRadialContraction_M86133

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds

open Module IntermediateFieldIndependence_2 Filter

namespace SubmoduleCoordinates_1

theorem curve_function_field_base_change {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
    [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [IsCurveFunctionField k₀ F₀]
    [∀ i, IsCurveFunctionField k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i}
    {sp : ∀ i, Place_1 k₀ F₀ → Place_1 k (F i)} (L : Bou_101) (commuting_matrix_polynomial_relation : PlaceSpecialization U φ Φ sp)
    {Q : ∀ i, Place_1 k (F i)} (hQ : IndependentTriple U Φ Q) (P : Place_1 k₀ F₀) : ∀ᶠ i in U, Q i ≠ sp i P := by
  obtain ⟨f, hf⟩ : ∃ f, f ∉ P.R := by
    by_contra h
    exact P.ne_top (eq_top_iff.mpr fun a _ => not_not.mp fun ha => h ⟨a, ha⟩)
  have hf' : ¬ P.finrank_le_sum_local_contributions 0 f := fun h => hf ((L.field_algebra_condition_4 k₀ F₀ P f).mpr h)
  filter_upwards [hQ f, commuting_matrix_polynomial_relation.ge P 0 f] with i h1 h2 h3
  rw [h3, L.field_algebra_condition_4 k (F i)] at h1
  exact hf' (h2.mp h1)

end SubmoduleCoordinates_1

open SubmoduleCoordinates_1 in
theorem valued_independence_criterion : valuation_independence_bound_2 := by
  intro L h_loc_10636 h_loc_23090 h_loc_4534 I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_loc_23776 X₀ X sp hx commuting_matrix_polynomial_relation w
  obtain ⟨hK, h_arg_9316, hg⟩ := h_loc_23090 I U k₀ F₀ k F φ Φ h_loc_23776 X₀ X sp hx commuting_matrix_polynomial_relation
  have eva_108 : ∀ i, Nonempty (Place_1 k (F i)) := fun i =>
    have := L.algebraic_field_condition_1 k (F i); inferInstance
  have hA : ∀ q ∈ X₀.R w 0, ∀ᶠ i in U, Φ i q ∈ (X i).R w 0 := by
    intro q hq
    have hq' : ∀ P : Place_1 k₀ F₀, P.finrank_le_sum_local_contributions (-((w : ℤ) • X₀.K + 0) P) q :=
      (L.algebraic_extension_condition_1 k₀ F₀ _ q).mp hq
    have key : ∀ Q : ∀ i, Place_1 k (F i),
        ∀ᶠ i in U, (Q i).finrank_le_sum_local_contributions (-((w : ℤ) • (X i).K + 0) (Q i)) (Φ i q) := by
      intro Q
      rcases commuting_matrix_polynomial_relation.all Q with hQ | ⟨P, hP⟩
      ·
        have hS : ∀ᶠ i in U, ∀ P ∈ X₀.K.support, Q i ≠ sp i P :=
          (Filter.eventually_all_finset _).mpr fun P _ => curve_function_field_base_change L commuting_matrix_polynomial_relation hQ P
        filter_upwards [hS, h_arg_9316, hQ q] with i h1 h2 h3
        have h0 : (X i).K (Q i) = 0 := by
          by_contra h
          obtain ⟨P, hP, hPQ⟩ := h2 (Q i) h
          exact h1 P (Finsupp.mem_support_iff.mpr hP) hPQ
        simp only [add_zero, Finsupp.smul_apply, h0, smul_zero, neg_zero]
        exact (L.field_algebra_condition_4 k (F i) (Q i) _).mp h3
      · filter_upwards [hP, hK P, commuting_matrix_polynomial_relation.ge P (-((w : ℤ) • X₀.K + 0) P) q] with i h1 h2 h3
        rw [h1]
        simp only [add_zero, Finsupp.smul_apply] at h3 hq' ⊢
        rw [h2]
        exact h3.mpr (hq' P)
    filter_upwards [eventually_forall_of_forall_eventually_1 U (fun i (Q : Place_1 k (F i)) =>
    Q.finrank_le_sum_local_contributions (-((w : ℤ) • (X i).K + 0) Q) (Φ i q)) key] with i hi
    exact (L.algebraic_extension_condition_1 k (F i) _ _).mpr hi
  refine ⟨hA, fun hg2 hw r f hf => ?_⟩
  obtain ⟨hli, hlo_136⟩ := hf
  have hdim : ∀ (K' : Type) [Field K'] [Algebra k K'] [IsCurveFunctionField k K'] (Y : Frame k K'),
      prime_matrix_condition_of_siegel_geometry k K' = prime_matrix_condition_of_siegel_geometry k₀ F₀ → finrank k (Y.R w 0) = finrank k₀ (X₀.R w 0) := by
    intro K' _ _ _ Y h_loc_2516
    obtain ⟨-, h1, h2⟩ := h_loc_4534 k K' Y w (h_loc_2516 ▸ hg2)
    obtain ⟨-, h_arg_2315, h_arg_7398⟩ := h_loc_4534 k₀ F₀ X₀ w hg2
    rcases Nat.lt_or_ge w 2 with h | h
    · have : w = 1 := by omega
      rw [h1 this, h_arg_2315 this, h_loc_2516]
    · rw [h2 h, h_arg_7398 h, h_loc_2516]
  have hr : finrank k₀ (X₀.R w 0) = r := by
    rw [← hlo_136, finrank_span_eq_card hli, Fintype.card_fin]
  filter_upwards [h_loc_10636 I U k₀ F₀ k F φ Φ h_loc_23776 r f hli, hg, (Filter.eventually_all.mpr fun j =>
    hA (f j) (hlo_136 ▸ Submodule.subset_span ⟨j, rfl⟩))] with i h1 h2 h3
  refine ⟨h1, ?_⟩
  have := (h_loc_4534 k (F i) (X i) w (h2 ▸ hg2)).1
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr h3)
  · rw [finrank_span_eq_card h1, Fintype.card_fin, hdim (F i) (X i) h2, hr]

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds
