module
public import P.TendstoCoeffSumSmul_M37836
public import P.QuadruplePairOfBounded_M86660
public import P.UniformizationOfBasisImages_M24216
public import P.WeightSequenceBounds_M17198
public import P.EvalWeightedHomogeneousScale_M73749
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.FiniteResidueFamilies
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1 FiniteMeasureModels

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : BlowupSequenceOpenCover L}

section h_arg_10388

variable {S : rational_scale_bound} {D : Type} [Fintype D] [DecidableEq D]

theorem initial_trace_relation (X : invariant_pair_family S D) : observable_relation (X.X 0) (exi_114 X.indexed_characteristic_locus X.V) := by
  intro ω ω' h
  simp only [exi_114, Prod.mk.injEq] at h
  funext c
  simp [invariant_pair_family.X, invariant_pair_family.level_integer_value, invariant_pair_family.T, h.1, h.2]

theorem levels_eq_of_same_fiber (X : invariant_pair_family S D) {ω ω' : characteristic_locus} (h_loc_23015 : X.indexed_characteristic_locus ω = X.indexed_characteristic_locus ω') (hV : X.V ω = X.V ω')
    (hA : X.A ω = X.A ω') : ∀ j, X.T j ω = X.T j ω' ∧ X.level_integer_value j ω = X.level_integer_value j ω' := by
  have h_mem_970 : ∀ j, X.level_integer_value j ω = X.level_integer_value j ω' := by
    intro j
    funext c
    simp only [invariant_pair_family.level_integer_value, hV, hA]
  intro j
  refine ⟨?_, h_mem_970 j⟩
  induction j with
  | zero =>
    funext c
    simp only [invariant_pair_family.T, h_loc_23015]
  | succ j ih =>
    funext c
    simp only [invariant_pair_family.T, ih, h_mem_970 j]

theorem derived_coordinate_congr (X : invariant_pair_family S D) {ω ω' : characteristic_locus} (h_loc_23015 : X.indexed_characteristic_locus ω = X.indexed_characteristic_locus ω') (hV : X.V ω = X.V ω')
    (hA : X.A ω = X.A ω') (j : ℕ) : X.X' j ω = X.X' j ω' := by
  obtain ⟨adj_101, ha0⟩ := levels_eq_of_same_fiber X h_loc_23015 hV hA j
  obtain ⟨pol_110, harnack_imaginary_part⟩ := levels_eq_of_same_fiber X h_loc_23015 hV hA (j + 1)
  funext c
  simp only [invariant_pair_family.X', invariant_pair_family.X, adj_101, ha0, pol_110, harnack_imaginary_part]

end h_arg_10388

theorem exists_uniform_weight_relation (hH : Quantitative_1.galois_field_measure_condition L) : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.WeightSequenceData,
    ∀ j < F.S.r, quadruple_pair_condition E.w.toExt {weight_sequence_value F j} {F.B, wt F j} := by
  refine ⟨0, fun E _ F j hj => ?_⟩
  let eventually_eq_of_equal_invariants : Fin F.S.r := ⟨j, hj⟩
  let T : characteristic_locus → mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion := fun ω => F.X.U ω eventually_eq_of_equal_invariants
  let T' : characteristic_locus → mem_of_coordinate_extension E.w.D F.S.Ω × mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform × ((i : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N ((i : ℕ) + 1))) ×
      ({i : Fin F.S.r // i ≠ eventually_eq_of_equal_invariants} → mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) :=
    fun ω => (F.X.indexed_characteristic_locus ω, F.X.V ω, F.X.A ω, fun i => F.X.U ω i)
  let e0 := Equiv.piSplitAt eventually_eq_of_equal_invariants (fun _ : Fin F.S.r => mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion)
  let e : (mem_of_coordinate_extension E.w.D F.S.Ω × mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform × ((i : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N ((i : ℕ) + 1))) ×
      (Fin F.S.r → mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion)) ≃ (mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion × (mem_of_coordinate_extension E.w.D F.S.Ω × mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform ×
      ((i : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N ((i : ℕ) + 1))) × ({i : Fin F.S.r // i ≠ eventually_eq_of_equal_invariants} → mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion))) :=
    { toFun := fun p => ((e0 p.2.2.2).1, (p.1, p.2.1, p.2.2.1, (e0 p.2.2.2).2))
      invFun := fun p => (p.2.1, p.2.2.1, p.2.2.2.1, e0.symm (p.1, p.2.2.2.2))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hP : siegel_uniformization_1 (exi_114 T T') := FiniteMeasureModels.siegel_uniformization_comp_equiv F.X.eventually_norm_sub_fderiv_le_second_variable e
  obtain ⟨-, hT', -⟩ := uniform_pair_iff.1 hP
  have hU : siegel_uniformization_1 F.X.U := by
    obtain ⟨-, h_arg_1734, -⟩ := uniform_pair_iff.1 (F.X.eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 (exi_114 F.X.indexed_characteristic_locus (exi_114 F.X.V (exi_114 F.X.A F.X.U))))
    obtain ⟨-, hAU, -⟩ := uniform_pair_iff.1 h_arg_1734
    exact (uniform_pair_iff.1 hAU).2.1
  have h_loc_10156 : ∀ k (hk : k < F.S.r), siegel_uniformization_1 fun ω => F.X.U ω ⟨k, hk⟩ := fun k hk => (joint_iff_marginals_and_independence.1 hU).1 ⟨k, hk⟩
  have h_loc_3113 : ∀ k, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e k) := fun k =>
    ⟨F.one_le_m.trans F.nat_abs_le_level_bound, F.index_le_scale_size, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, PlaceFamily.FinitePlaceMeasure.weight_sequence_power_series_condition F k⟩
  have hcone := (box_cone_and_is_closed_of_bounded_parameters (X := E.w.W.M.F) T').1
  have hoff : ∀ k, k ≠ j → bou_100 T' (weight_sequence_value F k) := by
    intro k hkj
    by_cases hk : k < F.S.r
    · have h_loc_24996 : observable_relation (fun ω => F.X.U ω ⟨k, hk⟩) T' := by
        intro ω ω' h
        have eva_108 : (⟨k, hk⟩ : Fin F.S.r) ≠ eventually_eq_of_equal_invariants := fun h' => hkj (congrArg Fin.val h')
        exact congrArg (fun p => p.2.2.2 ⟨⟨k, hk⟩, eva_108⟩) h
      rw [weight_sequence_value, dif_pos hk]
      exact bou_100.mono (E.ℛ.fix _ (h_loc_3113 k) F.small_range_sequence (h_loc_10156 k hk)) h_loc_24996
    · rw [weight_sequence_value, dif_neg hk]
      exact hcone.zero
  have hX' : ∀ i : ℕ, observable_relation (F.X.X' i) T' := by
    intro i ω ω' h
    simp only [T', Prod.mk.injEq] at h
    exact derived_coordinate_congr F.X h.1 h.2.1 h.2.2.1 i
  have h_loc_6126 : bou_100 T' F.weight_sequence_field_element := by
    refine hcone.prime_power_fiber_scaling_finset_sum fun i _ => hcone.smul _ _ ?_
    exact bou_100.mono (bounded_parameter_set_of_loc (hT'.1.smooth_curve_pair_function (hX' i))) (hX' i)
  have core_of_structural_hypotheses : bou_100 T' (tendsto_coeff_sum_smul F (j + 1)) := hcone.prime_power_fiber_scaling_finset_sum fun i _ => hoff _ (by omega)
  have h_loc_24386 : siegel_uniformization_1 (F.X.X 0) := by
    have h0 := F.X.uniformization_of_basis_images 0 (Nat.zero_le _)
    have h1 := (uniform_pair_iff.1 (uniform_pair_iff.1 h0).2.1).1
    exact (joint_iff_marginals_and_independence.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have h_loc_4067 : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m (E.frame_vanishing_and_independence F.v) :=
    ⟨F.exists_uniform_encoding_bounds.1, F.exists_uniform_encoding_bounds.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, F.exists_uniform_encoding_bounds.2.2.2.1⟩
  have hfB : observable_relation (F.X.X 0) T' := by
    intro ω ω' h
    simp only [T', Prod.mk.injEq] at h
    exact initial_trace_relation F.X ω ω' (by simp only [exi_114, Prod.mk.injEq]; exact ⟨h.1, h.2.1⟩)
  have hB : bou_100 T' F.B := bou_100.mono (E.ℛ.fix (F.X.X 0) h_loc_4067 F.exists_uniform_encoding_bounds.2.2.2.2 h_loc_24386) hfB
  have hR : bou_100 T (weight_sequence_value F j) := by
    rw [weight_sequence_value, dif_pos hj]
    exact E.ℛ.fix _ (h_loc_3113 j) F.small_range_sequence (h_loc_10156 j hj)
  refine ExtendedRiemannHypothesis_1.EquivariantResidueModel.quadruple_pair_of_bounded hP ?_ ?_
  · intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    exact hR
  · intro z hz
    rcases hz with rfl | hz
    · exact hB
    · rw [Set.mem_singleton_iff.1 hz]
      exact hcone.box _ core_of_structural_hypotheses _ (hcone.smul _ _ h_loc_6126)

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.FiniteResidueFamilies

end
