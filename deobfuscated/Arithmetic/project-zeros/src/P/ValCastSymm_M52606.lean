module

public import P.ScaleStepHypotheses_M34784
public import P.SiegelUniformizationResidueBox_M78387
public import P.FinsetSumCharacterCongr_M81169
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.FinsetSumCharacterCongr_M94857
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.ResidueCardinality

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

variable {w : com_125.FlatUltrafilterModel}

namespace ResidueEvaluation

theorem val_cast_symm {a b : ℕ} (h : a = b) (x : ZMod b) :
    ((Equiv.cast (congrArg ZMod h)).symm x).val = x.val := by
  subst h; rfl

end ResidueEvaluation

theorem residue_window_estimate {sc : RationalUltrascale} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {P : σ → RootEnumerationCertificate}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (J : ∀ α, w.InvariantPairApproximation sc (q α) (root_window_weight h η P α))
    (ζ' : ∀ α, α ∈ (Finset.univ : Finset σ) → ResidueCellEstimate w sc (q' α) (root_window_weight h η P α))
    (hζ : ∀ α (hα : α ∈ (Finset.univ : Finset σ)), prime_power_residue_family_condition.ResidueMomentBounds (ζ' α hα))
    (Y : Inv_100 w (∀ k : σ × Fin N, ZMod (complex_region N Finset.univ q q' k))) {R D o d ε' : ℝ}
    (hY : ∀ Z : characteristic_locus → ∀ k : σ × Fin N, ZMod (complex_region N Finset.univ q q' k), siegel_uniformization_1 Z →
      dist (Y.Y Z)
          (((Inv_100.box (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).toInv_100)
            (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).toInv_100)).exi_108
            (assemble_residue_box N Finset.univ q q') (siegel_uniformization_residue_box N Finset.univ q q')).Y Z) ≤ d ∧
        w.WeightedFiberEstimate (Y.Y Z) R D o)
    (hd : d ≤ ε' * Real.sqrt (Fintype.card (σ × Fin N))) :
    Nonempty (RationalBoxApproximation w sc h η (fun p : σ × Fin N => P p.1) (fun p : σ × Fin N => q' p.1) D R o ε') := by
  have hbq : ∀ k : σ × Fin N, complex_region N Finset.univ q q' k = q' k.1 := fun k => if_pos (Finset.mem_univ _)
  let e : (∀ k : σ × Fin N, ZMod (complex_region N Finset.univ q q' k)) ≃ (∀ k : σ × Fin N, ZMod (q' k.1)) :=
    Equiv.piCongrRight fun k => Equiv.cast (congrArg ZMod (hbq k))
  have hu : ∀ X : characteristic_locus → (∀ k : σ × Fin N, ZMod (q' k.1)), siegel_uniformization_1 X → siegel_uniformization_1 fun o => e.symm (X o) :=
    fun X hX => FiniteMeasureModels.siegel_uniformization_comp_equiv hX e.symm
  refine ⟨⟨fun p => ζ' p.1 (Finset.mem_univ p.1), fun p => hζ p.1 (Finset.mem_univ p.1), Y.exi_108 e.symm hu,
    fun X hX => (hY _ (hu X hX)).2, fun X hX => ?_⟩⟩
  set AnalyticActionHypotheses : characteristic_locus → ∀ k : σ × Fin N, ZMod (complex_region N Finset.univ q q' k) := fun o => e.symm (X o) with h_le_452
  have h1 := (hY AnalyticActionHypotheses (hu X hX)).1
  set Z₂ := fun o => (assemble_residue_box N Finset.univ q q' (AnalyticActionHypotheses o)).1 with h_loc_9389
  set Z₃ := fun o => (assemble_residue_box N Finset.univ q q' (AnalyticActionHypotheses o)).2 with h_ne_219
  have int_109 : siegel_uniformization_1 (exi_114 Z₂ Z₃) := siegel_uniformization_residue_box N Finset.univ q q' AnalyticActionHypotheses (hu X hX)
  obtain ⟨h_arg_14011, -, -⟩ := uniform_pair_iff.1 int_109
  have h_loc_19368 : ∀ o (k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)}), Z₂ o k = X o k.1 := by
    intro o k
    show (((e.symm (X o)) k.1).val : ZMod (q' k.1.1)) = X o k.1
    rw [show ((e.symm (X o)) k.1).val = (X o k.1).val from
      ResidueEvaluation.val_cast_symm (hbq k.1) (X o k.1), ZMod.natCast_zmod_val]
  have hempty : IsEmpty {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} :=
    ⟨fun k => k.2 (Finset.mem_univ _)⟩
  have h0 : (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).toInv_100).Y Z₃ = 0 := by
    change prime_power_fiber_scaling_finset_sum Finset.univ _ = 0
    exact Ari_102.PrimeLocalAnalysis.finset_sum_character_eq_zero fun i _ => (IsEmpty.false i).elim
  obtain ⟨h_loc_18213, hindep⟩ := joint_iff_marginals_and_independence.1 h_arg_14011
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar hindep (x := fun k => (ζ' k.1.1 k.2).toInv_100.Y fun o => Z₂ o k)
    fun k => ⟨mem_polar_cone_of_eq_zero w.A.prod ((ζ' k.1.1 k.2).toInv_100.mean _ (h_loc_18213 k)), (ζ' k.1.1 k.2).toInv_100.fix _ (h_loc_18213 k)⟩
  have hpi : (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).toInv_100).Y Z₂ =
      (Inv_100.wei_100 fun p : σ × Fin N => (ζ' p.1 (Finset.mem_univ p.1)).toInv_100).Y X := by
    change prime_power_fiber_scaling_finset_sum Finset.univ _ = prime_power_fiber_scaling_finset_sum Finset.univ _
    rw [← Finset.map_univ_equiv (Equiv.subtypeUnivEquiv (fun k : σ × Fin N => Finset.mem_univ k.1)).symm,
      PrimeAverages.sum_character_map h_loc_5357 _ fun k _ => hmem _]
    refine finset_sum_character_congr_1 fun k _ => ?_
    simp only [h_loc_19368]
    rfl
  have hlo_102 : ((Inv_100.box (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∈ (Finset.univ : Finset σ)} => (ζ' k.1.1 k.2).toInv_100)
      (Inv_100.wei_100 fun k : {k : σ × Fin N // k.1 ∉ (Finset.univ : Finset σ)} => (J k.1.1).toInv_100)).exi_108
      (assemble_residue_box N Finset.univ q q') (siegel_uniformization_residue_box N Finset.univ q q')).Y AnalyticActionHypotheses =
      (Inv_100.wei_100 fun p : σ × Fin N => (ζ' p.1 (Finset.mem_univ p.1)).toInv_100).Y X := by
    change (Inv_100.wei_100 _).Y Z₂ ⊞₂ (Inv_100.wei_100 _).Y Z₃ = _
    rw [h0, box_zero_eq_top, hpi]
  rw [hlo_102] at h1
  exact le_trans h1 hd

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.ResidueCardinality
