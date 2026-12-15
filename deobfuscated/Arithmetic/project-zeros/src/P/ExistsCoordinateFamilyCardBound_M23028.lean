module

public import P.ExistsResidueSpecialization_M80458
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.SmoothHomogeneousPresentation_M15920
public import P.PolarFamilyComparison_M02951
public import P.UniformizedPolarFamilyBound_M00967
public import P.ResidueAlgebraMapMul_M37888

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldCounting
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_coordinate_family_card_bound : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : Option ι → galois_weight_type L) (q : Option ι → ℕ)
      [∀ i, NeZero (q i)] (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)), (Fintype.card (Option ι) : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.EncodingSizeBounds m (a i) (q i)) → E.coordinate_extension_condition X →
      matrix_family_bilinear_form (E.commute_or_bounded_common_multiple (a none) (q none) (X none))
               (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i)))) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h_loc_6021⟩ := BlowupSequenceOpenCover.exists_annihilator_mod_principal (L := L) k
  obtain ⟨c₂, h_le_8740⟩ := BlowupSequenceOpenCover.joint_coordinate_measure (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m a q _ X hcard ha blo_104
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_max_left _ _)
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (le_max_right _ _)
  have int_109 : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (le_trans (by norm_num) E.number_field_measure_eq) κ
  let T' : characteristic_locus → ∀ i : ι, mem_of_coordinate_extension E.w.D (q (some i)) := fun ω i => X (some i) ω
  have h_loc_6447 : siegel_uniformization_1 (fun ω => (X none ω, T' ω)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv blo_104 (Equiv.piOptionEquivProd (β := fun o => mem_of_coordinate_extension E.w.D (q o)))
  have hJs : E.coordinate_extension_condition (fun i : ι => X (some i)) := FiniteMeasureModels.uniformization_right (E := X none) (E' := T') h_loc_6447
  have hXs : ∀ i : ι, siegel_uniformization_1 (X (some i)) :=
    fun i => ((joint_iff_marginals_and_independence (E := fun i : ι => X (some i))).1 hJs).1 i
  have hcs : (Fintype.card ι : ℝ) ≤ E.Z ^ κ := by
    have h := hcard
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one] at h
    linarith
  have h_loc_3113 : ∀ i : ι, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (a (some i)) :=
    fun i => ⟨(ha (some i)).1, (ha (some i)).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (ha (some i)).2.2.2.1⟩
  set v := E.residue_family_element (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i))
  have h_loc_5388 : bou_100 T' v :=
    ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bounded_parameter_set_family hJs _ (fun i => E.ℛ.preserved_under_nonneg_shift (X (some i)) (h_loc_3113 i) (ha (some i)).2.2.2.2 (hXs i))
      (fun i => E.ℛ.fix (X (some i)) (h_loc_3113 i) (ha (some i)).2.2.2.2 (hXs i))
  have h_loc_20958 : bou_100 T' (0 : E.w.W.M.F) := fun g _ => by
    have h := smul_finset_sum_character_1 g (∅ : Finset Empty) (fun j : Empty => (j.elim : E.w.W.M.F))
    simpa [prime_power_fiber_scaling_finset_sum] using h
  have h0 : ∀ u : Empty → E.w.W.M.F, prime_power_fiber_scaling_finset_sum Finset.univ u = 0 := fun u => by simp [prime_power_fiber_scaling_finset_sum]
  have htv : E.ultrafilter_bounded v := by
    have ht := h_le_8740 E h_loc_11752 (μ := Empty) m (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i))
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hcs (by simpa using int_109) (fun i => ha (some i)) hXs
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    simp only [one_smul, h0, MetricCone.box_zero_eq_top] at ht
    exact ht
  have exc_101 : E.ultrafilter_bounded 0 := by
    have ht := h_le_8740 E h_loc_11752 (ν := Empty) (μ := Empty) m (fun _ => 0) (fun _ => 1)
      (fun j => j.elim) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) (by simpa using int_109)
      (by simpa using int_109) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
      (fun j => j.elim) (fun j => j.elim)
    simpa only [h0, MetricCone.box_zero_eq_top] using ht
  have hs := h_loc_6021 E h_loc_9427 m (q none) (a none) (X none) T' 0 v (ha none) h_loc_6447 h_loc_20958 h_loc_5388 exc_101 htv
  rw [MetricCone.box_zero_eq_top] at hs
  have h_loc_6837 : E.S.dist_le_of_rare_residue_error (0 : E.w.W.M.F) = 0 := by
    have h := ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.residue_algebra_map_mul E.S 0 (0 : E.w.W.M.F)
    simpa [zero_smul] using h
  have h_loc_19530 : matrix_family_bilinear_form (0 : E.S.R.F) (E.S.dist_le_of_rare_residue_error v) = 0 := by simp [matrix_family_bilinear_form, isi_100, dist_comm]
  rw [h_loc_6837, h_loc_19530, zero_add] at hs
  exact hs

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldCounting

end
