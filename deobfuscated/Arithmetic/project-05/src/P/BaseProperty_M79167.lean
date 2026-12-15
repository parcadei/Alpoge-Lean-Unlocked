module
public import P.IndexBlockHypothesis_M62425

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open Module

namespace index_block_hypothesis_1

theorem number_field_bound_mono {F : Type} [Field F] {δ : ℕ} {f : HomogeneousBinaryMap F δ} {B B' : ℕ} (h : f.binary_map_bound_condition B)
    (hB : B ≤ B') : f.binary_map_bound_condition B' :=
  le_trans h (by exact_mod_cast hB)

theorem intermediate_field_finrank_le {F : Type} [Field F] [NumberField F] (E : IntermediateField ℚ F) :
    finrank ℚ E ≤ finrank ℚ F := by
  rw [← Module.finrank_mul_finrank ℚ E F]
  exact Nat.le_mul_of_pos_right _ Module.finrank_pos

end index_block_hypothesis_1

open index_block_hypothesis_1 in
theorem base_property : index_block_hypothesis_1 := by
  intro h_arg_4026 hMin h_arg_5464 h_loc_22492 h_loc_10044 h_arg_6219 H δ hδ d
  classical
  let has_normalized_inverse_data : ℕ → ℕ := fun d' => Classical.choose (H δ hδ d')
  refine ⟨max (2 * δ + 2) ((Finset.range (d + 1)).sup has_normalized_inverse_data), ?_⟩
  intro F _ _ hF f
  by_cases hf : f.binary_map_bound_condition (2 * δ + 2)
  · exact number_field_bound_mono hf (le_max_left _ _)
  have hf2 : ¬ f.binary_map_bound_condition 2 := fun h => hf (number_field_bound_mono h (by omega))
  obtain ⟨g, M, hfg, hg⟩ := hMin F δ f hf2
  rw [← h_arg_4026 F δ f g M _ hfg]
  have hg2 : ¬ g.binary_map_bound_condition (2 * δ + 2) := fun h => hf ((h_arg_4026 F δ f g M _ hfg).1 h)
  set E := IntermediateField.adjoin ℚ {t : F | g.projective_iterates_proportional ![t, 1]}
  have hsub : ∀ t : F, g.projective_iterates_proportional ![t, 1] → t ∈ E := fun t ht => IntermediateField.subset_adjoin ℚ _ ht
  obtain ⟨c, hc, h_loc_15537⟩ := h_arg_5464 F E.toSubfield δ g hsub hg2
  obtain ⟨h, hh⟩ := h_loc_22492 F E δ g c hc h_loc_15537
  have hnorm : h.RelatedMatrixImages := h_arg_6219 F δ g c h hg hc hh
  have : NumberField E := NumberField.of_intermediateField E
  have h_loc_4519 : finrank ℚ E ≤ d := hF ▸ intermediate_field_finrank_le E
  have h_loc_18314 : h.binary_map_bound_condition (has_normalized_inverse_data (finrank ℚ E)) :=
    Classical.choose_spec (H δ hδ (finrank ℚ E)) E rfl h hnorm
  refine number_field_bound_mono (h_loc_10044 F E δ g h c hc hh hsub _ h_loc_18314) ?_
  exact le_trans (Finset.le_sup (f := has_normalized_inverse_data) (Finset.mem_range.2 (by omega))) (le_max_right _ _)

end w_arith.uniform_boundedness_of_preperiodic_points
