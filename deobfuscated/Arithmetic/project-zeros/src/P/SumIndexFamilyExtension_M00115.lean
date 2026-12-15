module

public import P.PadicCoefficientBound_M63279
public import P.UpdateRightExponentsInl_M13094

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.ModularFiberCounts

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.CutOutInWeight_1.field_extension_and_tuple_algebraicity

variable {w : FlatUltrafilterModel} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

theorem sum_index_family_extension (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]
    (F₀ : ∀ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ sum_index_finset σ₁ σ₀}, Inv_100 w (ZMod (update_right_exponents q q' k.1.1)))
    (F₁ : ∀ α, Inv_100 w (ZMod (q α))) :
    SquareCornerBounds (push (exi_108 (sum_index_residue_coordinates N q q') (padic_coefficient_bound N q q')
        ((Inv_100.box (Inv_100.wei_100 F₀) (Inv_100.wei_100 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ sum_index_finset σ₁ σ₀} => F₁ k.1.1)).exi_108
          (assemble_residue_box N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q')) (siegel_uniformization_residue_box N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q')))))
      (Inv_100.wei_100 fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)) 0 := by
  intro X hX
  obtain ⟨U, hU, hUX⟩ := exists_independent_subset_rank_bound (∀ k : σ₀ × Fin N, ZMod (q' k.1)) hX.1
  have h_le_5808 : siegel_uniformization_1 (exi_114 X U) := uniform_pair_iff.2 ⟨hX, hU, hUX.symm⟩
  rw [push_family_apply_1 _ X U h_le_5808]
  set b : characteristic_locus → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (ExtendedRiemannHypothesis_1.complex_region N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') k) :=
    fun o => sum_index_residue_coordinates N q q' (exi_114 X U o)
  have h_subset_15 : siegel_uniformization_1 b := uniformization_comp_1 (padic_coefficient_bound N q q') _ h_le_5808
  set Z₂ := fun o => (ExtendedRiemannHypothesis_1.assemble_residue_box N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') (b o)).1
  set Z₃ := fun o => (ExtendedRiemannHypothesis_1.assemble_residue_box N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') (b o)).2
  have int_109 : siegel_uniformization_1 (exi_114 Z₂ Z₃) := siegel_uniformization_residue_box N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') b h_subset_15
  obtain ⟨h_arg_14011, h_arg_13973, hI⟩ := uniform_pair_iff.1 int_109
  have h_loc_19368 : ∀ o (k : σ₁ × Fin N), Z₃ o (left_index_compl_equiv N k) = X o k := by
    intro o k
    exact zmod_val_cast_roundtrip (update_right_exponents_inl N q q' k.1 k.2) (X o k)
  have h_loc_24996 : observable_relation X Z₃ := by
    intro ω ω' h
    funext k
    rw [← h_loc_19368 ω k, ← h_loc_19368 ω' k, h]
  have hY : ((Inv_100.box (Inv_100.wei_100 F₀) (Inv_100.wei_100 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ sum_index_finset σ₁ σ₀} =>
      F₁ k.1.1))).Y (exi_114 Z₂ Z₃) = (Inv_100.wei_100 F₀).Y Z₂ ⊞₂
        (Inv_100.wei_100 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ sum_index_finset σ₁ σ₀} => F₁ k.1.1).Y Z₃ := rfl
  change dist (filtration_level_condition_bounded_filtration_map X ((Inv_100.box (Inv_100.wei_100 F₀) (Inv_100.wei_100 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ sum_index_finset σ₁ σ₀} =>
      F₁ k.1.1)).Y (exi_114 Z₂ Z₃))) _ ≤ 0
  rw [hY, filtration_add_independent hI h_loc_24996 (mem_polar_cone_of_eq_zero w.A.prod ((Inv_100.wei_100 F₀).mean Z₂ h_arg_14011))
    ((Inv_100.wei_100 F₀).fix Z₂ h_arg_14011) ((Inv_100.wei_100 _).fix Z₃ h_arg_13973)]
  obtain ⟨h_loc_18213, hindep⟩ := joint_iff_marginals_and_independence.1 h_arg_13973
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar hindep (x := fun k => (F₁ k.1.1).Y fun o => Z₃ o k)
    fun k => ⟨mem_polar_cone_of_eq_zero w.A.prod ((F₁ k.1.1).mean _ (h_loc_18213 k)), (F₁ k.1.1).fix _ (h_loc_18213 k)⟩
  have twisted_real_part_cosine_bound : (Inv_100.wei_100 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ sum_index_finset σ₁ σ₀} => F₁ k.1.1).Y Z₃ =
      (Inv_100.wei_100 fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X := by
    change prime_power_fiber_scaling_finset_sum Finset.univ _ = prime_power_fiber_scaling_finset_sum Finset.univ _
    rw [← Finset.map_univ_equiv (left_index_compl_equiv (σ₀ := σ₀) N),
      PrimeAverages.sum_character_map h_loc_5357 (left_index_compl_equiv N).toEmbedding fun k _ => hmem _]
    refine finset_sum_character_congr_1 fun k _ => ?_
    change (F₁ (Sum.inl k.1)).Y (fun o => Z₃ o (left_index_compl_equiv N k)) = _
    simp only [h_loc_19368]
  have hfix : filtration_level_condition_bounded_filtration_map X ((Inv_100.wei_100 fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X) =
      (Inv_100.wei_100 fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X :=
    Had_100.pro_108 ((box_cone_and_is_closed_of_bounded_parameters X).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters X).2) ((Inv_100.wei_100 _).fix X hX)
  rw [twisted_real_part_cosine_bound, hfix, dist_self]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ModularFiberCounts
