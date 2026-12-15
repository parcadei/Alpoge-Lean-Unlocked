module
public import P.PairedCoordinateValue_M45825
public import P.GaloisFieldMeasureCondition_M09036
public import P.JointParameterComparison_M07352
public import P.LiftChangeIndex_M20150
public import P.BilinearFormLowerBound_M83736
public import P.BoundedParameterSetFamily_M35002
public import P.EntropyLeLogCardOfLoc_M03106

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.GaloisFamilies.GaloisMeasure_8

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_auxiliary_polynomial_bound : ∀ infinite_place_bounds_1 : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (eval_sum_elim_eq_algebra_map_mul : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q) (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q'),
      E.galois_coordinate_compatibility_1 infinite_place_bounds_1 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses →
    ∀ (Θ : ι → galois_weight_type L) (s : ℝ), (∀ b, galois_weight_type.power_series_evaluation_condition E.g m (Θ b)) → s ≤ E.A → E.g.β ≤ s →
    ∀ (a : galois_weight_type L) (k₁ : κ), E.EncodingSizeBounds m a q →
      -(E.sc.e * E.sc.T ^ 2) ≤ matrix_family_bilinear_form (E.ℛ.pow_100 a q (X k₁)) (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) ⊞₂
          (s / E.A).toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) := by
  intro infinite_place_bounds_1
  refine ⟨infinite_place_bounds_1 + 1, ?_⟩
  intro E hE ι κ _ _ _ _ eval_sum_elim_eq_algebra_map_mul m q q' _ _ X SiegelGeometryCoreHypotheses hF Θ s h_mem_1067 hsA _ a k₁ h_loc_15316
  classical
  haveI := E.w.is_dense_of_hypotheses
  obtain ⟨hU, h_loc_24996⟩ := lift_change_index E eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses infinite_place_bounds_1 hF
  obtain ⟨_, _, h_loc_3583, _, _, h_arg_1943, _, h_le_5948, h_arg_13441, _, _, _⟩ := hF
  set k := eval_sum_elim_eq_algebra_map_mul k₁ with hk
  let Ab : characteristic_locus → (κ → mem_of_coordinate_extension E.w.D q) := fun o j => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses j o
  let T : characteristic_locus → mem_of_coordinate_extension E.w.D q' × (κ → mem_of_coordinate_extension E.w.D q) := fun o => (SiegelGeometryCoreHypotheses k o, Ab o)
  let T' : characteristic_locus → ({b // b ≠ k} → mem_of_coordinate_extension E.w.D q') := fun o b => SiegelGeometryCoreHypotheses b.1 o
  let e₁ : (ι → mem_of_coordinate_extension E.w.D q') × (κ → mem_of_coordinate_extension E.w.D q) ≃
      (mem_of_coordinate_extension E.w.D q' × ({b // b ≠ k} → mem_of_coordinate_extension E.w.D q')) × (κ → mem_of_coordinate_extension E.w.D q) :=
    Equiv.prodCongr (Equiv.piSplitAt k (fun _ => mem_of_coordinate_extension E.w.D q')) (Equiv.refl _)
  let e₂ : (mem_of_coordinate_extension E.w.D q' × ({b // b ≠ k} → mem_of_coordinate_extension E.w.D q')) × (κ → mem_of_coordinate_extension E.w.D q) ≃
      (mem_of_coordinate_extension E.w.D q' × (κ → mem_of_coordinate_extension E.w.D q)) × ({b // b ≠ k} → mem_of_coordinate_extension E.w.D q') :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      (Equiv.prodAssoc _ _ _).symm)
  have h_loc_10516 : siegel_uniformization_1 (exi_114 T T') := by
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv hU (e₁.trans e₂)
    convert h using 1
    funext o
    rfl
  have hUX : siegel_uniformization_1 (fun o k' => X k' o) := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun o b => SiegelGeometryCoreHypotheses b o) h_loc_3583
  have h_loc_8872 : siegel_uniformization_1 (fun o b => SiegelGeometryCoreHypotheses b o) := FiniteMeasureModels.uniformization_right (E := fun o k' => X k' o) h_loc_3583
  have h_loc_10156 : siegel_uniformization_1 (X k₁) := ((joint_iff_marginals_and_independence (E := fun k' => X k')).1 hUX).1 k₁
  have h_mem_1589 : ∀ b, siegel_uniformization_1 (SiegelGeometryCoreHypotheses b) := ((joint_iff_marginals_and_independence (E := fun b => SiegelGeometryCoreHypotheses b)).1 h_loc_8872).1
  have h_loc_3909 : Loc Ab := (FiniteMeasureModels.uniformization_right (E := fun o b => SiegelGeometryCoreHypotheses b o) hU).1
  have h_le_4924 : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a := ⟨h_loc_15316.1, h_loc_15316.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_loc_15316.2.2.2.1⟩
  have h_le_163 : ∀ b, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (Θ b) := fun b =>
    ⟨h_loc_15316.1, h_loc_15316.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h_mem_1067 b⟩
  set x := E.ℛ.pow_100 a q (X k₁) with hx
  set t : ℝ≥0 := (s / E.A).toNNReal with ht
  set x' := t • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses with hx'
  set u' := prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ k) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) with hu'
  have h_loc_732 : observable_relation (X k₁) T := by
    intro ω ω' h
    apply (h_loc_24996 k₁).1 ω ω'
    have h1 : SiegelGeometryCoreHypotheses k ω = SiegelGeometryCoreHypotheses k ω' := congrArg Prod.fst h
    have h2 : Ab ω = Ab ω' := congrArg Prod.snd h
    exact Prod.ext h1 (congrFun h2 k₁)
  have h_le_675 : observable_relation Ab T := fun ω ω' h => congrArg Prod.snd h
  have hxF : bou_100 T x := (E.ℛ.fix (X k₁) h_le_4924 h_le_5948 h_loc_10156).mono h_loc_732
  have h_loc_6434 : mem_polar_cone_1 x := E.ℛ.preserved_under_nonneg_shift (X k₁) h_le_4924 h_le_5948 h_loc_10156
  have h_ne_zero_1014 : E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses = witt_lift_matrix_condition E.w.W Ab := rfl
  have h_loc_22620 : bou_100 T x' := by
    have h0 : bou_100 T (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) := by rw [h_ne_zero_1014]; exact (bounded_parameter_set_of_loc h_loc_3909).mono h_le_675
    intro g hg
    rw [hx', smul_comm, h0 g hg]
  have h_loc_20992 : mem_polar_cone_1 x' := by rw [hx', h_ne_zero_1014]; exact (mem_polar_cone_of_local h_loc_3909).smul t
  have h_loc_24211 : bou_100 T' u' := by
    refine com_125.Field.Quantitative_1.subspace_bound_condition.LocalFieldMeasure.bounded_parameter_set_family E.w _ fun b hb => ?_
    refine (E.ℛ.fix (SiegelGeometryCoreHypotheses b) (h_le_163 b) h_arg_13441 (h_mem_1589 b)).mono ?_
    intro ω ω' h
    exact congrFun h ⟨b, (Finset.mem_filter.1 hb).2⟩
  have h_loc_22953 : mem_polar_cone_1 u' :=
    com_125.Field.Quantitative_1.subspace_bound_condition.LocalFieldMeasure.polar_cone_of_bounded_parameters E.w _ fun b _ => E.ℛ.preserved_under_nonneg_shift (SiegelGeometryCoreHypotheses b) (h_le_163 b) h_arg_13441 (h_mem_1589 b)
  have h_loc_906 : bou_100 T' (0 : E.w.W.M.F) := by
    have h := com_125.Field.Quantitative_1.subspace_bound_condition.LocalFieldMeasure.bounded_parameter_set_family (Z := T') E.w (∅ : Finset ι)
      (u := fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) (fun b hb => absurd hb (Finset.notMem_empty b))
    simpa [prime_power_fiber_scaling_finset_sum] using h
  have h_le_4111 : mem_polar_cone_1 (0 : E.w.W.M.F) := Ari_102.PrimeLocalAnalysis.PrimeAverages.zero_mem_polar_cone
  have hsplit := (joint_parameter_comparison E.w h_loc_10516 hxF h_loc_22620 h_loc_906 h_loc_24211 h_loc_6434 h_loc_20992 h_le_4111 h_loc_22953).2
  rw [Ari_102.MetricCone.box_zero_eq_top, Ari_102.MetricCone.bilinear_form_zero_left, add_zero] at hsplit
  have hgoal : matrix_family_bilinear_form x (u' ⊞₂ x') = ↑t * matrix_family_bilinear_form x (witt_lift_matrix_condition E.w.W Ab) := by
    rw [Ari_102.MetricCone.binary_sum_comm, hsplit, hx', h_ne_zero_1014, Ari_102.MetricCone.matrix_family_bilinear_form_smul_right]
  rw [hgoal]
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hE.1
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_loc_7096 : H Ab ≤ E.sc.T ^ 2 := by
    have h1 : H Ab ≤ Real.log (Fintype.card (κ → mem_of_coordinate_extension E.w.D q)) := com_125.entropy_le_log_card_of_loc h_loc_3909
    have h2 : Real.log (Fintype.card (κ → mem_of_coordinate_extension E.w.D q)) = E.galois_weight_bound_3 κ q := by
      simp only [BlowupSequenceOpenCover.galois_weight_bound_3, mem_of_coordinate_extension, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      ring
    have h3 : E.Z ^ infinite_place_bounds_1 ≤ E.sc.T :=
      (pow_le_pow_right₀ map_zeta_ratio (Nat.le_succ infinite_place_bounds_1)).trans hE.2.1
    have h4 : E.sc.T ≤ E.sc.T ^ 2 := by nlinarith
    linarith
  have hN := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.AdelicIntegration_5.bilinear_form_lower_bound_1 E.ℛ hc1 h_le_4924 h_le_5948 h_loc_10156 h_loc_3909 h_loc_7096
  have exc_101 : (0 : ℝ) ≤ t := t.2
  have mem_base_of_mem_dvr_localizations : (t : ℝ) ≤ 1 := by
    rw [ht, Real.coe_toNNReal']
    exact max_le (div_le_one_of_le₀ hsA (NNReal.coe_nonneg _)) zero_le_one
  have h_loc_6344 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.ramification_index_pos.le (sq_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left hN exc_101
  have abv_100 := mul_le_mul_of_nonneg_right mem_base_of_mem_dvr_localizations h_loc_6344
  nlinarith

end ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.GaloisFamilies.GaloisMeasure_8

end
