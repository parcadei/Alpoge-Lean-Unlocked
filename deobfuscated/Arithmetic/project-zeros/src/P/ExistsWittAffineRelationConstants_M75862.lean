module

public import P.PairedCoordinateValue_M45825
public import P.GaloisFieldMeasureCondition_M09036
public import P.CoordinateExtensionFamilyBound_M95133
public import P.WittCoordinateModulusChange_M46293
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.AffineChartOfStalkCondition_M45251
public import P.LiftChangeIndex_M20150
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.PrimePowerLiftConditionReindex_M74183
public import P.FinsetSumCharacterCongr_M81169

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.GaloisFamilies.GaloisMeasure_8

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_witt_affine_relation_constants : ∀ infinite_place_bounds_1 k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (eval_sum_elim_eq_algebra_map_mul : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q) (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q'),
      E.galois_coordinate_compatibility_1 infinite_place_bounds_1 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses →
    ∀ (r : ℕ) (Θ : ι → galois_weight_type L) (s : ℝ), (∀ b, galois_weight_type.power_series_evaluation_condition E.g m (Θ b)) → (∀ b, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.RelativeDifferentialPointData m r q → E.RelativeDifferentialPointData m r q' → (r : ℝ) ≤ E.Z ^ 3 → s ≤ E.A → E.g.β ≤ s → ∀ k₁ : κ,
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 (Θ (eval_sum_elim_eq_algebra_map_mul k₁)) q (X k₁))) (E.S.dist_le_of_rare_residue_error (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) ⊞₂
               (s / E.A).toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses)) ≤ (E.Z ^ k)⁻¹ := by
  intro infinite_place_bounds_1 k
  obtain ⟨k', c₁, h₁⟩ := BlowupSequenceOpenCover.coordinate_extension_family_bound_1 (L := L) (infinite_place_bounds_1 + 2) k
  obtain ⟨c₂, h₂⟩ := NumberFieldGaloisActions.witt_coordinate_modulus_change (L := L) infinite_place_bounds_1
  obtain ⟨c₃, h₃⟩ := BlowupSequenceOpenCover.joint_coordinate_measure (L := L) infinite_place_bounds_1
  obtain ⟨c₄, h₄⟩ := GaloisFamilies.affine_chart_of_stalk_condition (L := L) infinite_place_bounds_1
  refine ⟨k', max c₁ (max c₂ (max c₃ c₄)), ?_⟩
  intro E hE ι κ _ _ _ _ eval_sum_elim_eq_algebra_map_mul m q q' _ _ X SiegelGeometryCoreHypotheses hF r Θ s h_mem_1067 h_loc_23210 hS hS' hr hsA _ k₁
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_max_left _ _)
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have h_loc_13482 : E.AffineRelationSystem c₃ := hE.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h_ne_zero_608 : E.AffineRelationSystem c₄ := hE.mono (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h_mem_558 := NumberFieldGaloisActions.lift_change_index E eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses infinite_place_bounds_1 hF
  obtain ⟨Ê, h_arg_6611, h_arg_1855⟩ := h₂ E h_loc_11752 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses hF r hS' k₁
  obtain ⟨hm1, h_loc_17113, hU, hι, -, h_le_2500, -, h_le_5948, h_arg_13441, -, -, -⟩ := id hF
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_loc_17113.trans E.scale_identity
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos map_zeta_ratio
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_le_1699 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ pol_110) E.log_terms_le_fractional_powers.1.2.2.2.1
  have h_ne_zero_861 : (0 : ℝ) < (E.A : ℝ) := by
    rw [BlowupSequenceOpenCover.A, Real.coe_toNNReal _ (mul_nonneg (by linarith) h_diff.le)]
    exact mul_pos (by linarith) h_diff
  have h_loc_7287 : E.EncodingSizeBounds m (Θ (eval_sum_elim_eq_algebra_map_mul k₁)) q := ⟨hm1, hmn, h_loc_17113, h_mem_1067 _, h_le_5948⟩
  have h_loc_11908 : ∀ b, E.EncodingSizeBounds m (Θ b) q' := fun b => ⟨hm1, hmn, h_loc_17113, h_mem_1067 b, h_arg_13441⟩
  have h_le_163 : ∀ b, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_mem_1067 b⟩
  have h_loc_8965 := h₄ E h_ne_zero_608 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses hF Θ s h_mem_1067 hsA (Θ (eval_sum_elim_eq_algebra_map_mul k₁)) k₁ h_loc_7287
  have hUX : siegel_uniformization_1 (fun o k => X k o) :=
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := fun o k => X k o) (E' := fun o b => SiegelGeometryCoreHypotheses b o) hU
  have h_loc_8872 : siegel_uniformization_1 (fun o b => SiegelGeometryCoreHypotheses b o) :=
    FiniteMeasureModels.uniformization_right (E := fun o k => X k o) (E' := fun o b => SiegelGeometryCoreHypotheses b o) hU
  have h_loc_3096 : siegel_uniformization_1 (X k₁) := (joint_iff_marginals_and_independence.mp hUX).1 k₁
  obtain ⟨h_le_6741, h_le_1237⟩ := (joint_iff_marginals_and_independence (E := fun b => SiegelGeometryCoreHypotheses b)).1 h_loc_8872
  have hme_110 : siegel_uniformization_1 (fun o k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o) :=
    FiniteMeasureModels.uniformization_right (E := fun o b => SiegelGeometryCoreHypotheses b o) (E' := fun o k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o) h_mem_558.1
  set V : characteristic_locus → (κ → mem_of_coordinate_extension E.w.D q) × ({b : ι // b ≠ eval_sum_elim_eq_algebra_map_mul k₁} → mem_of_coordinate_extension E.w.D q') :=
    fun o => ((fun k' => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k' o), fun b => SiegelGeometryCoreHypotheses b.1 o) with h_arg_13208
  let log_104 : mem_of_coordinate_extension E.w.D q ≃ (Unit → mem_of_coordinate_extension E.w.D q) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  have blo_104 : siegel_uniformization_1 (fun o (_ : Unit) => X k₁ o) := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_3096 log_104
  let h_loc_11593 : mem_of_coordinate_extension E.w.D (E.P ^ r) × ((κ → mem_of_coordinate_extension E.w.D q) × ({b : ι // b ≠ eval_sum_elim_eq_algebra_map_mul k₁} → mem_of_coordinate_extension E.w.D q')) ≃
      (Unit → mem_of_coordinate_extension E.w.D (E.P ^ r)) × ((κ → mem_of_coordinate_extension E.w.D q) × ({b : ι // b ≠ eval_sum_elim_eq_algebra_map_mul k₁} → mem_of_coordinate_extension E.w.D q')) :=
    Equiv.prodCongr
      { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl } (Equiv.refl _)
  have hUV : siegel_uniformization_1 (fun o => ((fun _ : Unit => Ê o), V o)) := FiniteMeasureModels.siegel_uniformization_comp_equiv h_arg_6611 h_loc_11593
  haveI := E.w.toExt.is_dense_of_hypotheses
  obtain ⟨𝒦, hK, hlo_123, -⟩ := exists_pairing_cone_subset_polar (W := E.w.W) h_le_1237 (x := fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b))
    (fun b => ⟨E.ℛ.preserved_under_nonneg_shift _ (h_le_163 b) h_arg_13441 (h_le_6741 b), E.ℛ.fix _ (h_le_163 b) h_arg_13441 (h_le_6741 b)⟩)
  have is_unit_of_matrix_base_change : (Finset.univ : Finset {b : ι // b ≠ eval_sum_elim_eq_algebra_map_mul k₁}).map (Function.Embedding.subtype _) =
      Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁ := by
    ext b; simp
  have hsub : prime_power_fiber_scaling_finset_sum (Finset.univ : Finset {b : ι // b ≠ eval_sum_elim_eq_algebra_map_mul k₁}) (fun i => E.ℛ.pow_100 (Θ i.1) q' (SiegelGeometryCoreHypotheses i.1)) =
      prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) := by
    rw [← is_unit_of_matrix_base_change, PrimeAverages.sum_character_map hK (Function.Embedding.subtype _) (fun i _ => hlo_123 _)]
    rfl
  have hcard : Real.log (Fintype.card (κ → mem_of_coordinate_extension E.w.D q)) = E.galois_weight_bound_3 κ q := by
    rw [ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.galois_weight_bound_3]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  have h_le_7367 : Real.log (Fintype.card (κ → mem_of_coordinate_extension E.w.D q)) ≤ E.Z ^ infinite_place_bounds_1 := hcard.trans_le h_le_2500
  have h_le_3102 : (Fintype.card {b : ι // b ≠ eval_sum_elim_eq_algebra_map_mul k₁} : ℝ) ≤ E.Z ^ infinite_place_bounds_1 :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) hι
  have mem_base_of_mem_dvr_localizations : (s / (E.A : ℝ)).toNNReal ≤ 1 := Real.toNNReal_le_one.2 ((div_le_one h_ne_zero_861).2 hsA)
  have h_loc_13816 : E.ultrafilter_bounded (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) ⊞₂
      (s / E.A).toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) := by
    have h := h₃ E h_loc_13482 (ν := {b : ι // b ≠ eval_sum_elim_eq_algebra_map_mul k₁}) (μ := Unit) m (fun b => Θ b.1) (fun _ => q')
      (fun b => SiegelGeometryCoreHypotheses b.1) (fun _ => κ → mem_of_coordinate_extension E.w.D q) (fun _ o k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o) (fun _ => 1)
      (fun _ => (s / (E.A : ℝ)).toNNReal) h_le_3102
      (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ map_zeta_ratio)
      (fun b => h_loc_11908 b.1) (fun b => h_le_6741 b.1) (fun _ => hme_110) (fun _ => h_le_7367) (fun _ => le_rfl) (fun _ => mem_base_of_mem_dvr_localizations)
    rw [← hsub]
    simpa [Finset.univ_unique, BlowupSequenceOpenCover.paired_coordinate_value_2] using h
  have h_loc_17331 : bou_100 V (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) ⊞₂
      (s / E.A).toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) := by
    have hb : bou_100 V (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b))) :=
      (box_cone_and_is_closed_of_bounded_parameters V).1.prime_power_fiber_scaling_finset_sum fun b hb => bou_100.mono (E.ℛ.fix (SiegelGeometryCoreHypotheses b) (h_le_163 b) h_arg_13441 (h_le_6741 b)) fun ω ω' h =>
        congrFun (congrArg Prod.snd h) ⟨b, (Finset.mem_filter.1 hb).2⟩
    have hA : bou_100 V (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) := bou_100.mono (bounded_parameter_set_of_loc hme_110.1) fun ω ω' h => congrArg Prod.fst h
    exact (box_cone_and_is_closed_of_bounded_parameters V).1.box _ hb _ ((box_cone_and_is_closed_of_bounded_parameters V).1.smul _ _ hA)
  have hres := h₁ E h_loc_9427 (ν := Unit) m r (fun _ => Θ (eval_sum_elim_eq_algebra_map_mul k₁)) (fun _ => q) (fun _ => X k₁) (fun _ => Ê) V
    (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) ⊞₂
      (s / E.A).toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses)
    (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ map_zeta_ratio) h_loc_17113 hr (fun _ => h_loc_7287)
    (fun _ => h_loc_23210 _) (fun _ => hS) blo_104 hUV (fun _ => h_arg_1855) h_loc_13816 h_loc_8965.2.2.2.2.2 h_loc_17331
  have hsum : E.residue_family_element (fun _ : Unit => Θ (eval_sum_elim_eq_algebra_map_mul k₁)) (fun _ => q) (fun _ => X k₁) = E.ℛ.pow_100 (Θ (eval_sum_elim_eq_algebra_map_mul k₁)) q (X k₁) := by
    simp [BlowupSequenceOpenCover.residue_family_element, Finset.univ_unique]
  rw [hsum] at hres
  exact hres

end ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.GaloisFamilies.GaloisMeasure_8

end
