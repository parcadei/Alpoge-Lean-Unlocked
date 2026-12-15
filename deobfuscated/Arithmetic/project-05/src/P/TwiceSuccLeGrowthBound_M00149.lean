module
public import P.DedekindIdealOfUniformBounds_M20550
public import P.BaseProperty_M79167

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1

open w_arith.uniform_boundedness_of_preperiodic_points w_arith.uniform_boundedness_of_preperiodic_points.index_block_hypothesis_1 Module

namespace dedekind_ideal_of_uniform_bounds

theorem twice_succ_le_growth_bound (B : ℕ → ℕ → ℕ) (δ d : ℕ) :
    2 * δ + 2 ≤ homogeneous_family_growth_bound B δ d := by
  unfold homogeneous_family_growth_bound
  omega

theorem le_growth_bound_of_le (B : ℕ → ℕ → ℕ) {δ d d' : ℕ} (hd : d' ≤ d) :
    B δ d' ≤ homogeneous_family_growth_bound B δ d := by
  unfold homogeneous_family_growth_bound
  have : B δ d' ≤ ∑ d'' ∈ Finset.range (d + 1), B δ d'' :=
    Finset.single_le_sum (f := fun d'' => B δ d'') (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  omega

end dedekind_ideal_of_uniform_bounds

open dedekind_ideal_of_uniform_bounds in
theorem primitive_recursive_condition_1 : dedekind_ideal_of_uniform_bounds := by
  intro h_arg_4026 hMin h_arg_5464 h_loc_22492 h_loc_10044 h_arg_6219 B H δ hδ d F _ _ hF f
  classical
  by_cases hf : f.binary_map_bound_condition (2 * δ + 2)
  · exact number_field_bound_mono hf (twice_succ_le_growth_bound B δ d)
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
  have h_loc_18314 : h.binary_map_bound_condition (B δ (finrank ℚ E)) := H δ hδ (finrank ℚ E) E rfl h hnorm
  exact number_field_bound_mono (h_loc_10044 F E δ g h c hc hh hsub _ h_loc_18314) (le_growth_bound_of_le B h_loc_4519)

end w_arith.uniform_boundedness_of_preperiodic_points.ExplicitInequalities_1
