import P.CutOutInWeight_M09808
import P.ExistsGenericEvaluation_M04898

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair

open Module
open scoped Classical

theorem valuation_submodule_condition_3 : valuation_field_extension_property := by
  intro hL k F _ _ _ _ U E E₀ hU hdim
  have : IsAlgClosed k := IsCurveFunctionField.is_alg_closed (k := k) (F := F)
  have hbot : ¬ U ≤ ⊥ := by
    intro h
    rw [le_bot_iff] at h
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨s', h_arg_4311, h_ne_zero_1008, h_arg_795⟩ := GeneratingSet.exists_generic_evaluation hL hU E.support ⊥ hbot
  rw [Submodule.mem_bot] at h_ne_zero_1008
  have hTfin : {P : Place_1 k F | P.valuation_pow_degree_le_of_total_degree_le s' ≠ -E P}.Finite := by
    apply ((hL.algebraic_relation k F s' h_ne_zero_1008).union E.support.finite_toSet).subset
    intro P hP
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, Finsupp.mem_support_iff, not_or,
      not_not] at h hP
    exact hP (by rw [h.1, h.2, neg_zero])
  have hlo_136 : ¬ U ≤ Submodule.span k {s'} := by
    intro h
    have h1 := Submodule.finrank_mono h
    rw [finrank_span_singleton h_ne_zero_1008] at h1
    omega
  obtain ⟨s₀, h_arg_915, hs₀s, h_arg_3113⟩ := GeneratingSet.exists_generic_evaluation hL hU hTfin.toFinset _ hlo_136
  have h_ne_zero_838 : s₀ ≠ 0 := fun h => hs₀s (h ▸ Submodule.zero_mem _)
  obtain ⟨f, hf⟩ : ∃ f, f = s₀ / s' := ⟨_, rfl⟩
  have hnc : ∀ c : k, f ≠ algebraMap k F c := by
    intro c hc
    apply hs₀s
    have h_loc_17166 : s₀ = c • s' := by rw [Algebra.smul_def, ← hc, hf, div_mul_cancel₀ _ h_ne_zero_1008]
    rw [h_loc_17166]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self s')
  obtain ⟨D, hD⟩ := hL.continuous_polynomial_eq k F f hnc
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Frame k F, Φ.D = D := ⟨⟨f, D, hD⟩, rfl⟩
  obtain ⟨c, -, hc⟩ := (Set.infinite_univ (α := k)).exists_notMem_finset
    ((E.support ∪ E₀.support ∪ Φ.K.support).image fun P => P.val f)
  obtain ⟨s, hs⟩ : ∃ s, s = s₀ - c • s' := ⟨_, rfl⟩
  have h_ne_zero_458 : f - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have hss : s = s' * (f - algebraMap k F c) := by
    rw [hs, hf, Algebra.smul_def]
    field_simp
  have hs0 : s ≠ 0 := by
    rw [hss]
    exact mul_ne_zero h_ne_zero_1008 h_ne_zero_458
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ P : Place_1 k F, P.valuation_pow_degree_le_of_total_degree_le s + E P = 0 ∨
      (P.valuation_pow_degree_le_of_total_degree_le s + E P = 1 ∧ E P = 0 ∧ E₀ P = 0 ∧ P.valuation_pow_degree_le_of_total_degree_le s' = 0) := by
    intro P
    have h_loc_18139 : P.finrank_le_sum_local_contributions (-E P) s' := (hL.algebraic_extension_condition_1 k F E s').1 (hU.1 h_arg_4311) P
    have h_loc_1335 : P.finrank_le_sum_local_contributions (-E P) s₀ := (hL.algebraic_extension_condition_1 k F E s₀).1 (hU.1 h_arg_915) P
    by_cases hT : P.valuation_pow_degree_le_of_total_degree_le s' = -E P
    · have hinv : P.finrank_le_sum_local_contributions (E P) s'⁻¹ :=
        Or.inr (by rw [P.valuation_exponent_inv_3 hL.intermediate_field_polynomial_condition_holds_6 h_ne_zero_1008, hT, neg_neg])
      have hfge : P.finrank_le_sum_local_contributions 0 f := by
        have h := P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 h_loc_1335 hinv
        rw [hf, div_eq_mul_inv]
        simpa using h
      have h_loc_12579 : P.valuation_pow_degree_le_of_total_degree_le s = -E P + P.valuation_pow_degree_le_of_total_degree_le (f - algebraMap k F c) := by
        rw [hss, hL.intermediate_field_polynomial_condition_holds_6 k F P _ _ h_ne_zero_1008 h_ne_zero_458, hT]
      by_cases h_le_1258 : P.val f = c
      · right
        have hnot : P ∉ E.support ∪ E₀.support ∪ Φ.K.support :=
          fun hm => hc (Finset.mem_image.mpr ⟨P, hm, h_le_1258⟩)
        simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
        obtain ⟨⟨hE, h_loc_16118⟩, hK⟩ := hnot
        have h1 : 1 ≤ P.valuation_pow_degree_le_of_total_degree_le (f - algebraMap k F c) := by
          rcases P.sub_residue_mem_next hL.field_extension_condition_31 hfge with h | h
          · rw [h_le_1258] at h
            exact absurd h h_ne_zero_458
          · rwa [h_le_1258] at h
        have hD1 : Φ.D (f - algebraMap k F c) = 1 := by
          rw [hΦ, map_sub, hD, Derivation.map_algebraMap, sub_zero]
        have h2 := GeneratingSet.valuation_exponent_eq_one_1 hL Φ P h_ne_zero_458 hD1 h1 hK
        exact ⟨by omega, hE, h_loc_16118, by omega⟩
      · left
        have hsplit : f - algebraMap k F c =
            algebraMap k F (P.val f - c) + (f - algebraMap k F (P.val f)) := by
          rw [map_sub]
          ring
        have h_loc_1941 : P.val f - c ≠ 0 := sub_ne_zero.mpr h_le_1258
        have h2 := (GeneratingSet.order_add_eq_of_higher_order_1 hL P (n := 0) ((map_ne_zero _).mpr h_loc_1941)
          (hL.field_algebra_condition k F P _ h_loc_1941) (by simpa using P.sub_residue_mem_next hL.field_extension_condition_31 hfge)).2
        rw [← hsplit] at h2
        omega
    · left
      have hP : P ∈ hTfin.toFinset := by simpa using hT
      have h0 := h_arg_3113 P hP
      have h' : P.finrank_le_sum_local_contributions (-E P + 1) s' := by
        rcases h_loc_18139 with h | h
        · exact absurd h h_ne_zero_1008
        · exact Or.inr (by omega)
      have hgt : P.finrank_le_sum_local_contributions (-E P + 1) (-(c • s')) := by
        apply P.local_bound_neg hL.intermediate_field_polynomial_condition_holds_6
        rw [Algebra.smul_def]
        simpa using P.place_bound_const_mul hL.intermediate_field_polynomial_condition_holds_6 (P.constant_regular_at_place hL.field_algebra_condition c) h'
      have h2 := (GeneratingSet.order_add_eq_of_higher_order_1 hL P h_ne_zero_838 h0 hgt).2
      rw [hs, sub_eq_add_neg, h2]
      omega
  have height_ratio_le : ∀ P, hol_100 k s P = P.valuation_pow_degree_le_of_total_degree_le s := holomorphic_order_eq_valuation_exponent hL.algebraic_relation hs0
  refine ⟨s, ?_, s', h_arg_4311, (hol_100 k s + E).support, hs0, h_ne_zero_1008, ?_, ?_⟩
  · rw [hs]
    exact U.sub_mem h_arg_915 (U.smul_mem c h_arg_4311)
  · have exists_weighted_homogeneous_monic_relation : (hol_100 k s + E).finrank_adjoin_le_card_of_galois_labels = E.finrank_adjoin_le_card_of_galois_labels := by
      rw [CartierDivisor.support_partial_degree_add, hL.algebra_condition_12 k F s hs0, zero_add]
    rw [← exists_weighted_homogeneous_monic_relation, CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum, Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, height_ratio_le] at hP
    simp only [Pi.add_apply, height_ratio_le]
    rcases exists_ad_nilpotent_eigenvector_of_row_pairings P with h | h
    · exact absurd h hP
    · exact h.1.symm
  · intro P hP
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, height_ratio_le] at hP
    rcases exists_ad_nilpotent_eigenvector_of_row_pairings P with h | h
    · exact absurd h hP
    · exact ⟨h.2.2.1, by omega, h.2.2.2⟩

end w_arith.IntermediateFieldIndependence_2.Pair
