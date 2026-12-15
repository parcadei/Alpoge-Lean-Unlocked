import P.AdmissibleSubobjectAction_M14858

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

theorem linear_independence_modular_bound : modular_basis_extension := by
  intro hS hK hP h_loc_24376 hB hL hW L _ S G e ζ lam D h_loc_15676 h_loc_9509
  obtain ⟨-, -, -, h_le_8549, h_arg_5286, -, -⟩ := hS L S
  have hf : ∀ β ∈ S.level_seven_fiber_relations, S.nonproportional_of_distinct_unit_residues (S.nonproportional_of_distinct_unit_residues β) = β ∧ S.nonproportional_of_distinct_unit_residues β ∈ S.level_seven_fiber_relations := fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (h_arg_5286 D.submodule_valuation_law β hn).2 hβ
    ⟨(h_le_8549 β hn h.1).2.2.1, h.2⟩
  have hlo_200 : ∀ β, 0 ≤ exists_monic_annihilator_of_commute S e lam β := fun β => by unfold exists_monic_annihilator_of_commute; positivity
  have h_loc_8027 := fun p => hW L S (exists_monic_annihilator_of_commute S e lam) p D.submodule_valuation_law fun β hβ =>
    ⟨hlo_200 β, by unfold exists_monic_annihilator_of_commute; rw [(hf β hβ).1, add_comm]⟩
  have h_ne_zero_861 : 0 ≤ G.A e ζ := by
    unfold ProductFieldAutomorphism.A submodule_spectral_weight
    positivity
  by_cases hA : 2 ≤ G.A e ζ
  · exact ⟨h_loc_8027 _ (.inl (by linarith)), .inl hA⟩
  obtain ⟨-, -, exi_138, diagonal_form_transform⟩ := hP L S G e ζ lam D
  have small : ∀ i, G.bou_100 i ∨ S.d i < 5000 := fun i => by
    by_contra h
    push Not at h
    exact hA (exi_138 i h.1 h.2)
  have sh := h_loc_24376 L S G e ζ lam D
  obtain ⟨l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr⟩ := hL L S D.submodule_valuation_law D.conn
  by_cases szp_100 : ∃ i, ¬G.bou_100 i ∧ 0 < S.d i
  · by_cases hsome : ∃ i, G.bou_100 i ∧ 0 < S.d i
    · obtain ⟨β, hβ, h1, h2⟩ := l1 {i | G.bou_100 i} hsome szp_100
      have eva_108 : (S.nonproportional_of_distinct_unit_residues β).1 ≠ β.1 := fun h => h1 (h ▸ h2)
      refine ⟨?_, .inr ⟨β, hβ, (sh β hβ).2.2 (fun h => (mem_filter.1 h).2.1 ((sh β hβ).2.1 h2)) (small _) (small _)⟩⟩
      rcases hB L S G e ζ lam D β hβ h1 h2 with h | ⟨g1, d1, h⟩ | ⟨h, β', hβ', e1, e2, h'⟩
      · exact h_loc_8027 _ (.inr (.inr (.inl ⟨β, hβ, .inl eva_108, by linarith⟩)))
      · exact .inr ⟨β, hβ, g1, d1, by linarith⟩
      · exact h_loc_8027 _ (.inr (.inr (.inr ⟨β, hβ, β', hβ', eva_108, e1, e2, by linarith⟩)))
    · have hd : ∀ i, S.d i < 5000 := fun i => (small i).elim
        (fun h => lt_of_le_of_lt (not_lt.1 fun h' => hsome ⟨i, h, h'⟩) (by norm_num)) id
      have hc := h_loc_15676.trans (exists_affine_fourth_power_repr 5000 hd (le_trans (by norm_num) h_loc_15676))
      have hc' : (10 : ℝ) ^ 20 ≤ 5000 * S.level_seven_fiber_relations.card := by exact_mod_cast hc
      have hsub : G.exists_full_root_presentation ⊆ S.level_seven_fiber_relations := filter_subset _ _
      have hcard : ((S.level_seven_fiber_relations \ G.exists_full_root_presentation).card : ℝ) + G.exists_full_root_presentation.card = S.level_seven_fiber_relations.card := by
        exact_mod_cast card_sdiff_add_card_eq_card hsub
      have h_loc_23147 : ∀ β ∈ S.level_seven_fiber_relations \ G.exists_full_root_presentation, 1 / 10 ^ 11 ≤ exists_monic_annihilator_of_commute S e lam β := fun β hβ =>
        (sh β (mem_sdiff.1 hβ).1).2.2 (mem_sdiff.1 hβ).2 (small _) (small _)
      have hsum := (card_nsmul_le_sum _ _ _ h_loc_23147).trans
        (sum_le_sum_of_subset_of_nonneg sdiff_subset fun β _ _ => hlo_200 β)
      rw [nsmul_eq_mul] at hsum
      push Not at hA
      obtain ⟨β, hβ⟩ : (S.level_seven_fiber_relations \ G.exists_full_root_presentation).Nonempty := by
        rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
        linarith
      exact ⟨h_loc_8027 _ (.inr (.inl (by linarith))), .inr ⟨β, (mem_sdiff.1 hβ).1, h_loc_23147 β hβ⟩⟩
  · have hfix : ∀ i, 0 < S.d i → G.bou_100 i := fun i hi => by_contra fun h => szp_100 ⟨i, h, hi⟩
    have hn : S.filtration_data_of_injective_cast ≠ ∅ := fun h => h_loc_9509.elim (fun h' => h' h) fun h' =>
      h' ((hK L S G e ζ lam D).2.2.2.2.2.2.2 fun i => hfix i (exists_square_decomposition_of_quartic h i))
    obtain ⟨β, hβ, h⟩ := exi_119 hn
    have h1 := (sh β hβ).1 (hfix _ (mem_filter.1 hβ).2) (hfix _ (mem_filter.1 (hf β hβ).2).2)
    exact ⟨h_loc_8027 _ (.inr (.inr (.inl ⟨β, hβ, h.imp_right fun h => by omega, by linarith⟩))),
      .inr ⟨β, hβ, le_trans (by norm_num) h1⟩⟩

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
