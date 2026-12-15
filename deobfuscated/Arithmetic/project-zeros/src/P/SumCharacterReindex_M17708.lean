module
public import P.SmulFinsetSumCharacter_M60441
public import P.SumEqZeroOfMomentsEqZero_M24467
public import P.CombineResidueFamilies_M10520
public import P.SquareCornerBounds_M08298
public import P.SumCharacterEqJointCondition_M70864
public import P.BoxConeOfObservable_M48550
public import P.FinsetSumCharacterCongr_M94857
public import P.SumCharacterMap_M52599
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates.ResidueLowerBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

private theorem sum_character_unit_prod {w : com_125.FlatUltrafilterModel} {κ : ℕ} {K : Set w.A.M.F} (hK : AdditivePairingCone K) (u : Fin κ → w.A.M.F)
    (hu : ∀ j, u j ∈ K) : prime_power_fiber_scaling_finset_sum Finset.univ u = prime_power_fiber_scaling_finset_sum Finset.univ fun φ : Unit × Fin κ => u φ.2 := by
  refine hK.sum_character_congr (fun j _ => hu j) (fun φ _ => hu φ.2) fun z _ => ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique] <;> rfl

private theorem sum_character_reindex {w : com_125.FlatUltrafilterModel} {κ m : ℕ} {K : Set w.A.M.F} (hK : AdditivePairingCone K)
    (u : (Unit × Fin κ) × Fin (m + 1) → w.A.M.F) (hu : ∀ α, u α ∈ K) :
    prime_power_fiber_scaling_finset_sum Finset.univ u =
      prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin κ => prime_power_fiber_scaling_finset_sum Finset.univ fun β : Unit × Fin (m + 1) => u (((), j), β.2) := by
  refine hK.sum_character_congr (fun α _ => hu α) (fun j _ => hK.finset_sum_mem_cone fun β _ => hu _) fun z hz => ?_
  rw [Finset.sum_congr rfl fun j _ => hK.sum_bilinear_form_le hz fun β _ => hu _]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique] <;> rfl

theorem residue_combination_comparison {w : com_125.FlatUltrafilterModel} {m κ q' N₁ : ℕ} [NeZero q'] [NeZero N₁]
    (ξ : Inv_100 w (Unit × Fin (m + 1) → ZMod q')) (ζ : Unit × Fin (m + 1) → Inv_100 w (ZMod N₁)) (c s : ℝ≥0) {δ : ℝ}
    (h : Le (combine_residue_families_1 (Q := fun _ : ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_family Unit κ m => q') (q := fun _ : ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_family Unit κ m => N₁))
      (FiniteIndexData.exi_108 (complex_period_condition.scale_box_equiv_1 fun _ : (Unit × Fin κ) × Fin (m + 1) => q')
        (FiniteIndexData.uniform_fibers_of_equiv (complex_period_condition.scale_box_equiv_1 fun _ : (Unit × Fin κ) × Fin (m + 1) => q'))
        (Inv_100.wei_100 fun _ : Unit × Fin κ => ξ))
      (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 c) (Inv_100.smul s (Inv_100.wei_100 fun α : ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_family Unit κ m => ζ ((), α.2)))) δ) :
    Le (fun (a : Fin κ → Unit × Fin (m + 1) → ZMod q') (d : Fin κ → Unit × Fin (m + 1) → ZMod N₁) j =>
        combine_residue_families_1 (a j) (d j))
      (Inv_100.wei_100 fun _ : Fin κ => ξ)
      (Inv_100.wei_100 fun _ : Fin κ => Inv_100.combine_siegel_families (Inv_100.wei_100 fun _ : Unit × Fin (m + 1) => Inv_100.differential_height_data_of_coordinates_2 c)
        (Inv_100.smul s (Inv_100.wei_100 ζ))) δ := by
  obtain ⟨-, h2⟩ := h
  have hbij : ∀ d : Fin κ → Unit × Fin (m + 1) → ZMod N₁,
      Function.Bijective fun a : Fin κ → Unit × Fin (m + 1) → ZMod q' => fun j => combine_residue_families_1 (a j) (d j) := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun j β => b j β - ((d j β).val : ZMod q'), ?_⟩⟩
    · funext j β
      have := congrFun (congrFun hab j) β
      simpa [combine_residue_families_1] using this
    · funext j β
      simp [combine_residue_families_1]
  refine ⟨hbij, fun A X h_le_5470 => ?_⟩
  beta_reduce
  obtain ⟨hA, hX, h_arg_4933⟩ := uniform_pair_iff.mp h_le_5470
  have hM : siegel_uniformization_1 (fun o j => combine_residue_families_1 (A o j) (X o j)) :=
    (Indep.finite_polynomial_system_estimate hA h_arg_4933 fun d => Equiv.ofBijective _ (hbij d)).1
  let projection_relations_vanish : ∀ R : Type, (Fin κ → Unit × Fin (m + 1) → R) ≃ ((Unit × Fin κ) × Fin (m + 1) → R) := fun R =>
    { toFun := fun a α => a α.1.2 ((), α.2), invFun := fun b j β => b (((), j), β.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  set A' : characteristic_locus → (Unit × Fin κ) × Fin (m + 1) → ZMod q' := fun o α => A o α.1.2 ((), α.2) with hA'
  set X' : characteristic_locus → (Unit × Fin κ) × Fin (m + 1) → ZMod N₁ := fun o α => X o α.1.2 ((), α.2) with hX'
  have hU' : siegel_uniformization_1 (fun o => (A' o, X' o)) :=
    FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv ((projection_relations_vanish _).prodCongr (projection_relations_vanish _))) _ h_le_5470
  have h_loc_6201 : siegel_uniformization_1 X' := (uniform_pair_iff.mp hU').2.1
  have key := h2 A' X' hU'
  have decode_assignment : ∀ B : characteristic_locus → Fin κ → Unit × Fin (m + 1) → ZMod q', siegel_uniformization_1 B →
      (Inv_100.wei_100 fun _ : Fin κ => ξ).Y B =
        (FiniteIndexData.exi_108 (complex_period_condition.scale_box_equiv_1 fun _ : (Unit × Fin κ) × Fin (m + 1) => q')
          (FiniteIndexData.uniform_fibers_of_equiv (complex_period_condition.scale_box_equiv_1 fun _ : (Unit × Fin κ) × Fin (m + 1) => q'))
          (Inv_100.wei_100 fun _ : Unit × Fin κ => ξ)).Y (fun o α => B o α.1.2 ((), α.2)) := by
    intro B hB
    obtain ⟨hU, hI⟩ := (joint_iff_marginals_and_independence (E := fun j ω => B ω j)).mp hB
    obtain ⟨K, hK, hmem, -⟩ := exists_pairing_cone_subset_polar hI (x := fun j => ξ.Y fun ω => B ω j)
      fun j => ⟨mem_polar_cone_of_eq_zero w.A.prod (ξ.mean _ (hU j)), ξ.fix _ (hU j)⟩
    exact sum_character_unit_prod hK _ hmem
  have E2 : (Inv_100.wei_100 fun _ : Fin κ => Inv_100.combine_siegel_families (Inv_100.wei_100 fun _ : Unit × Fin (m + 1) => Inv_100.differential_height_data_of_coordinates_2 c)
        (Inv_100.smul s (Inv_100.wei_100 ζ))).Y X =
      (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 c) (Inv_100.smul s (Inv_100.wei_100 fun α : ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_family Unit κ m => ζ ((), α.2)))).Y X' := by
    obtain ⟨hU', hI'⟩ := (joint_iff_marginals_and_independence (E := fun α ω => X' ω α)).mp h_loc_6201
    obtain ⟨h_loc_3583, h_loc_6593⟩ := (joint_iff_marginals_and_independence (E := fun j ω => X ω j)).mp hX
    have h_loc_17884 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' = prime_power_fiber_scaling_finset_sum Finset.univ fun α => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => X' o α :=
      (sum_character_eq_joint_condition w.A hI' hI'.1).symm
    obtain ⟨K₁, hK₁, hm₁, -⟩ := exists_pairing_cone_subset_polar hI' (x := fun α => c • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => X' o α)
      fun α => ⟨mem_polar_cone_of_eq_zero w.A.prod ((Inv_100.differential_height_data_of_coordinates_2 (w := w) c).mean _ (hU' α)), (Inv_100.differential_height_data_of_coordinates_2 (w := w) c).fix _ (hU' α)⟩
    obtain ⟨K₂, hK₂, hm₂, -⟩ := exists_pairing_cone_subset_polar hI' (x := fun α => s • (ζ ((), α.2)).Y fun o => X' o α)
      fun α => ⟨mem_polar_cone_of_eq_zero w.A.prod ((Inv_100.smul s (ζ ((), α.2))).mean _ (hU' α)),
        (Inv_100.smul s (ζ ((), α.2))).fix _ (hU' α)⟩
    have hP : ∀ j, (Inv_100.wei_100 fun _ : Unit × Fin (m + 1) => Inv_100.differential_height_data_of_coordinates_2 (w := w) c).Y (fun o => X o j) ∈
        parameter_fiber_set w.A (fun o => X o j) :=
      fun j => ⟨(Inv_100.wei_100 fun _ : Unit × Fin (m + 1) => Inv_100.differential_height_data_of_coordinates_2 (w := w) c).fix _ (h_loc_3583 j),
        (Inv_100.wei_100 fun _ : Unit × Fin (m + 1) => Inv_100.differential_height_data_of_coordinates_2 (w := w) c).mean _ (h_loc_3583 j)⟩
    have hQ : ∀ j, (Inv_100.smul s (Inv_100.wei_100 ζ)).Y (fun o => X o j) ∈ parameter_fiber_set w.A (fun o => X o j) :=
      fun j => ⟨(Inv_100.smul s (Inv_100.wei_100 ζ)).fix _ (h_loc_3583 j), (Inv_100.smul s (Inv_100.wei_100 ζ)).mean _ (h_loc_3583 j)⟩
    have hsplit := (dist_character_sum_le_1 w.A h_loc_6593 hP hQ).2
    have h_loc_1950 : prime_power_fiber_scaling_finset_sum Finset.univ (fun j => (Inv_100.wei_100 fun _ : Unit × Fin (m + 1) => Inv_100.differential_height_data_of_coordinates_2 (w := w) c).Y
        (fun o => X o j)) = c • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' := by
      rw [h_loc_17884, Ari_102.PrimeLocalAnalysis.smul_finset_sum_character]
      exact (sum_character_reindex hK₁ _ hm₁).symm
    have h_le_6457 : prime_power_fiber_scaling_finset_sum Finset.univ (fun j => (Inv_100.smul s (Inv_100.wei_100 ζ)).Y (fun o => X o j)) =
        s • prime_power_fiber_scaling_finset_sum Finset.univ (fun α : (Unit × Fin κ) × Fin (m + 1) => (ζ ((), α.2)).Y fun o => X' o α) := by
      rw [Ari_102.PrimeLocalAnalysis.smul_finset_sum_character, sum_character_reindex hK₂ _ hm₂]
      refine finset_sum_character_congr_1 fun j _ => ?_
      show s • prime_power_fiber_scaling_finset_sum Finset.univ (fun β => (ζ β).Y fun o => X o j β) = _
      exact Ari_102.PrimeLocalAnalysis.smul_finset_sum_character _ _ _
    show prime_power_fiber_scaling_finset_sum Finset.univ (fun j : Fin κ =>
        (Inv_100.wei_100 fun _ : Unit × Fin (m + 1) => Inv_100.differential_height_data_of_coordinates_2 (w := w) c).Y (fun o => X o j) ⊞₂
          (Inv_100.smul s (Inv_100.wei_100 ζ)).Y (fun o => X o j)) =
      c • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X' ⊞₂ s • prime_power_fiber_scaling_finset_sum Finset.univ (fun α : (Unit × Fin κ) × Fin (m + 1) => (ζ ((), α.2)).Y fun o => X' o α)
    rw [← hsplit, h_loc_1950, h_le_6457]
  rw [decode_assignment A hA, decode_assignment (fun o j => combine_residue_families_1 (A o j) (X o j)) hM, E2]
  exact key

end ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates.ResidueLowerBounds

end
