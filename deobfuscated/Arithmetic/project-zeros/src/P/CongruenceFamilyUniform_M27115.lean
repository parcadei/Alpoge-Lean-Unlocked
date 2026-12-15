module

public import P.TendstoCoeffSumSmul_M37836
public import P.FiniteTypeOfOpenFiberPoint_M62123
public import P.WeightSequenceBounds_M17198
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.BoundedParameterSetOfLoc_M68071
public import P.PrimePowerLiftConditionReindex_M74183
public import P.FinsetSumCharacterCongr_M94857

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.FiniteResidueFamilies
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : BlowupSequenceOpenCover L}

abbrev signed_weight_coordinate (F : E.WeightSequenceData) : Fin F.S.r ⊕ Fin F.S.r → Type :=
  Sum.elim (fun j => mem_of_coordinate_extension E.w.D (F.S.N j)) (fun _ => mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion)

instance fintype_weight_sequence_index (F : E.WeightSequenceData) (α : Fin F.S.r ⊕ Fin F.S.r) : Fintype (signed_weight_coordinate F α) :=
  match α with
  | .inl j => inferInstanceAs (Fintype (mem_of_coordinate_extension E.w.D (F.S.N j)))
  | .inr _ => inferInstanceAs (Fintype (mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion))

def combined_coordinates (F : E.WeightSequenceData) : ∀ α, characteristic_locus → signed_weight_coordinate F α
  | .inl j => F.X.X' j
  | .inr i => fun ω => F.X.U ω i

theorem congruence_family_uniform (F : E.WeightSequenceData) : siegel_uniformization_1 fun ω α => combined_coordinates F α ω := by
  have h3 := F.X.uniformization_of_basis_images F.S.r le_rfl
  obtain ⟨hA, h_le_5808, h_loc_10636⟩ := uniform_pair_iff.1 h3
  obtain ⟨_, hU, _⟩ := uniform_pair_iff.1 h_le_5808
  have h_loc_13232 : Ari_102.PrimeLocalAnalysis.Indep (fun ω (i : Fin F.S.r) => F.X.X' i ω) F.X.U :=
    Ari_102.PrimeLocalAnalysis.Indep.mono h_loc_10636 (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)
  have h2 : siegel_uniformization_1 (exi_114 (fun ω (i : Fin F.S.r) => F.X.X' i ω) F.X.U) := uniform_pair_iff.2 ⟨hA, hU, h_loc_13232⟩
  have h := FiniteMeasureModels.siegel_uniformization_comp_equiv h2 (Equiv.sumPiEquivProdPi (signed_weight_coordinate F)).symm
  convert h using 1
  funext ω α
  cases α <;> rfl

theorem flat (hH : Quantitative_1.galois_field_measure_condition L) : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.WeightSequenceData,
    ∃ 𝒦 : Set E.w.W.M.F, AdditivePairingCone 𝒦 ∧ (∀ i < F.S.r, weight_sequence_value F i ∈ 𝒦) ∧ F.weight_sequence_field_element ∈ 𝒦 := by
  refine ⟨0, fun E _ F => ?_⟩
  have hU := congruence_family_uniform F
  obtain ⟨h_loc_1831, h_loc_10636⟩ := joint_iff_marginals_and_independence.1 hU
  have hL := h_loc_10636.1
  have hm' : 1 ≤ F.m' := F.one_le_m.trans F.nat_abs_le_level_bound
  have hT : ∀ i : ℕ, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e i) := fun i =>
    ArithmeticMeasure_1.uniformization_of_encoding_bounds E ⟨hm', F.index_le_scale_size, F.index_le_scale, PlaceFamily.FinitePlaceMeasure.weight_sequence_power_series_condition F i, F.small_range_sequence⟩
  let x : Fin F.S.r ⊕ Fin F.S.r → E.w.W.M.F :=
    Sum.elim (fun j => witt_lift_matrix_condition E.w.W (F.X.X' j)) (fun i => E.ℛ.pow_100 (F.e i) F.S.nilpotent_period_map_det_norm_criterion (fun ω => F.X.U ω i))
  have hx : ∀ α, mem_polar_cone_1 (x α) ∧ bou_100 (combined_coordinates F α) (x α) := by
    rintro (j | i)
    · exact ⟨mem_polar_cone_of_local (hL (Sum.inl j)), bounded_parameter_set_of_loc (hL (Sum.inl j))⟩
    · exact ⟨E.ℛ.preserved_under_nonneg_shift (fun ω => F.X.U ω i) (hT i) F.small_range_sequence (h_loc_1831 (Sum.inr i)),
        E.ℛ.fix (fun ω => F.X.U ω i) (hT i) F.small_range_sequence (h_loc_1831 (Sum.inr i))⟩
  have : E.w.W.IsDense := Ext.is_dense_of_hypotheses E.w.toExt
  obtain ⟨𝒦, h_loc_5357, hmem, -⟩ := exists_pairing_cone_subset_polar (W := E.w.W) h_loc_10636 hx
  refine ⟨𝒦, h_loc_5357, fun i hi => ?_, ?_⟩
  · unfold weight_sequence_value
    rw [dif_pos hi]
    exact hmem (Sum.inr ⟨i, hi⟩)
  · unfold BlowupSequenceOpenCover.WeightSequenceData.weight_sequence_field_element
    exact h_loc_5357.finset_sum_mem_cone fun j _ => h_loc_5357.smul _ _ (hmem (Sum.inl j))

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.FiniteResidueFamilies

end
