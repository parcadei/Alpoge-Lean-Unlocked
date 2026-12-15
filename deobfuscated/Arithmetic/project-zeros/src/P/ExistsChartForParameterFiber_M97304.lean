module

public import P.Eval2PderivSumSmulMap_M00513
public import P.SeparatedScaleBounds_M23067
public import P.TranslatedFiberTransform_M76808
public import P.MatrixFamilyPairingComm_M10674
public import P.DisjointAverageNormDistBounds_M28661
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.BoundedParameterSetOfLoc_M68071
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.PairingSingletonEqIntegral_M94734
public import P.ResidueWeightEqSucc_M71103
public import P.FiltrationSumProjection_M65838
public import P.FiniteRangeComparison_M77547
public import P.EqZeroOfDerivationRelation_M91936

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

namespace CongruenceMeasure

section Vars

variable {Γ₁ Γ₂ : Type}

theorem loc_of_observable_relation {Z : characteristic_locus → Γ₁} {Z' : characteristic_locus → Γ₂} (h : Loc Z) (h' : observable_relation Z' Z) : Loc Z' := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => h' x y (hI hxy)⟩

theorem loc_pair_1 {Z : characteristic_locus → Γ₁} {Z' : characteristic_locus → Γ₂} (h : Loc Z) (h' : Loc Z') : Loc (exi_114 Z Z') := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, blo_104⟩ := h'
  refine ⟨I ∪ J, fun x y hxy => ?_⟩
  have h1 : Z x = Z y := hI fun i hi => hxy i (by rw [Finset.coe_union]; exact Or.inl hi)
  have h2 : Z' x = Z' y := blo_104 fun i hi => hxy i (by rw [Finset.coe_union]; exact Or.inr hi)
  show (Z x, Z' x) = (Z y, Z' y)
  rw [h1, h2]

theorem locus_measure_mono {P P' : characteristic_locus → Prop} (h : ∀ o, P o → P' o) : thi_100 P ≤ thi_100 P' :=
  measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

end Vars

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def exists_chart_for_parameter_fiber (v : marked_geometric_fiber) : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) where
  toFun p := (p.1, residue_translate p.2 (fiber_weight_transform v (lift p.1)))
  invFun p := (p.1, residue_translate p.2 (-fiber_weight_transform v (lift p.1)))
  left_inv p := Prod.ext rfl (funext fun α => by simp [residue_translate])
  right_inv p := Prod.ext rfl (funext fun α => by simp [residue_translate])

theorem trace_bound_residue_translate (v : marked_geometric_fiber) {X : characteristic_locus → ∀ α, ZMod (q' α)} {U : characteristic_locus → ∀ α, ZMod (q α)} (h : siegel_uniformization_1 (exi_114 X U)) :
    siegel_uniformization_1 (exi_114 X fun o => residue_translate (U o) (fiber_weight_transform v (lift (X o)))) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv h (exists_chart_for_parameter_fiber v)

theorem uniform_trace_residue_translation (v : marked_geometric_fiber) {X : characteristic_locus → ∀ α, ZMod (q' α)} {A : characteristic_locus → ∀ α, ZMod (q α)}
    (h : siegel_uniformization_1 (exi_114 X A)) : siegel_uniformization_1 (exi_114 X fun o => residue_translate (A o) (-fiber_weight_transform v (lift (X o)))) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv h (exists_chart_for_parameter_fiber v).symm

def residue_average (ρ₀ : ℝ≥0) (U : characteristic_locus → ∀ α, ZMod (q α)) : w.A.M.F :=
  prime_power_fiber_scaling_finset_sum (Finset.range r) (fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (U o)) ⊞₂
    ρ₀ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U

theorem bounded_residue_weight_of_loc (ρ₀ : ℝ≥0) {U : characteristic_locus → ∀ α, ZMod (q α)} (hU : Loc U) : bou_100 U (residue_average (w := w) ρ₀ U) := by
  refine ModularMeasures.exists_uniform_witt_bound_1 ?_ (ModularMeasures.bounded_and_zero_smul (bounded_parameter_set_of_loc hU) ρ₀)
  exact BoxCone.prime_power_fiber_scaling_finset_sum (box_cone_and_is_closed_of_bounded_parameters U).1 fun i _ =>
    bou_100.mono (bounded_parameter_set_of_loc (loc_of_observable_relation hU fun _ _ h => congrArg (restrict_residue_prefix i) h)) fun _ _ h => congrArg (restrict_residue_prefix i) h

theorem local_residue_weight_formula (ρ₀ : ℝ≥0) {U : characteristic_locus → ∀ α, ZMod (q α)} (hU : Loc U) : (residue_average (w := w) ρ₀ U).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  unfold residue_average
  rw [Mri_100.filtration_sum_projection, Mri_100.residue_weight_eq_succ, FiniteIndexData.projection_coloring_eq_zero_2 _ hU, mul_zero, add_zero, com_125.projection_weighted_sum_eq_zero]
  exact Finset.sum_eq_zero fun i _ =>
    FiniteIndexData.projection_coloring_eq_zero_2 _ (loc_of_observable_relation hU fun _ _ h => congrArg (restrict_residue_prefix i) h)

theorem dist_valuation_le_of_log_prod {T : Type} (π : (∀ α, ZMod (q α)) → T) {U U' : characteristic_locus → ∀ α, ZMod (q α)} (hU : Loc U)
    (hU' : Loc U') {τ S : ℝ} (hτ : 0 ≤ τ) (h : thi_100 (fun o => U o ≠ U' o) ≤ τ)
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => π (U o)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => π (U' o)) ≤ 2 * int_to_lex_product τ S := by
  classical
  have hl : ∀ {V : characteristic_locus → ∀ α, ZMod (q α)}, Loc V → Loc fun o => π (V o) := fun hV =>
    loc_of_observable_relation hV fun _ _ h => congrArg π h
  have hp : ∀ {V V' : characteristic_locus → ∀ α, ZMod (q α)}, thi_100 (fun o => V o ≠ V' o) ≤ τ →
      thi_100 (fun o => π (V o) ≠ id (π (V' o))) ≤ τ := fun hV =>
    (locus_measure_mono fun o ho he => ho (by rw [he]; rfl)).trans hV
  have h' : thi_100 (fun o => U' o ≠ U o) ≤ τ :=
    (locus_measure_mono fun o ho he => ho he.symm).trans h
  have hc : Real.log ((Finset.univ.image π).card : ℝ) ≤ S := by
    have h1 : ((Finset.univ.image π).card : ℝ) ≤ ∏ α, (q α : ℝ) := by
      have := Finset.card_image_le (s := Finset.univ) (f := π)
      rw [Finset.card_univ, Fintype.card_pi] at this
      simp only [ZMod.card] at this
      exact_mod_cast this
    have h0 : (0 : ℝ) < (Finset.univ.image π).card := by
      exact_mod_cast Finset.card_pos.mpr (Finset.univ_nonempty.image π)
    exact (Real.log_le_log h0 h1).trans hS
  exact com_125.finite_range_comparison w.A.toNormalizedMeasureAction (hl hU) (hl hU') id id (Finset.univ.image π)
    (Finset.univ.image π) (fun o => Finset.mem_image_of_mem π (Finset.mem_univ _))
    (fun o => Finset.mem_image_of_mem π (Finset.mem_univ _)) hτ (hp h) (hp h') hc hc

theorem residue_weight_distance_bound (ρ₀ : ℝ≥0) {U U' : characteristic_locus → ∀ α, ZMod (q α)} (hU : Loc U) (hU' : Loc U') {τ S : ℝ}
    (hτ : 0 ≤ τ) (h : thi_100 (fun o => U o ≠ U' o) ≤ τ) (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    dist (residue_average (w := w) ρ₀ U) (residue_average ρ₀ U') ≤ 2 * ((r : ℝ) + ρ₀) * int_to_lex_product τ S := by
  have height_bihomogeneous_le : ∀ i : ℕ, dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (U o))
      (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (U' o)) ≤ 2 * int_to_lex_product τ S := fun i =>
    dist_valuation_le_of_log_prod (restrict_residue_prefix i) hU hU' hτ h hS
  have h_loc_12449 : dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction U) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction U') ≤ 2 * int_to_lex_product τ S :=
    dist_valuation_le_of_log_prod id hU hU' hτ h hS
  unfold residue_average
  calc _ ≤ dist (prime_power_fiber_scaling_finset_sum (Finset.range r) fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (U o))
          (prime_power_fiber_scaling_finset_sum (Finset.range r) fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (U' o)) +
        dist (ρ₀ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U) (ρ₀ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction U') := MetricCone.dist_translate_scaled_sum _ _ _ _
    _ ≤ ∑ i ∈ Finset.range r, dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (U o))
          (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_residue_prefix i (U' o)) +
        ρ₀ * dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction U) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction U') :=
      add_le_add (dist_finset_sum_le_sum_dist_1 _ _ _) (le_of_eq (MetricCone.dist_smul_smul _ _ _))
    _ ≤ ∑ _i ∈ Finset.range r, 2 * int_to_lex_product τ S + ρ₀ * (2 * int_to_lex_product τ S) :=
      add_le_add (Finset.sum_le_sum fun i _ => height_bihomogeneous_le i) (mul_le_mul_of_nonneg_left h_loc_12449 ρ₀.2)
    _ = 2 * ((r : ℝ) + ρ₀) * int_to_lex_product τ S := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

theorem factor_data_apply (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (Y : Inv_100 w (∀ α, ZMod (q α))) {X : characteristic_locus → ∀ α, ZMod (q' α)}
    {U : characteristic_locus → ∀ α, ZMod (q α)} (h : siegel_uniformization_1 (exi_114 X U)) :
    (eval2_pderiv_sum_smul_map q' v ρ₀ Y).Y X = filtration_level_condition_bounded_filtration_map X (Y.Y (fun o => residue_translate (U o) (fiber_weight_transform v (lift (X o)))) ⊞₂ residue_average ρ₀ U) :=
  FiniteIndexData.push_family_apply_1 (invariant_siegel_product v ρ₀ Y) X U h

theorem residue_lift_apply (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (Y : Inv_100 w (∀ α, ZMod (q α))) {X : characteristic_locus → ∀ α, ZMod (q' α)}
    {A : characteristic_locus → ∀ α, ZMod (q α)} (h : siegel_uniformization_1 (exi_114 X A)) :
    (eval2_pderiv_sum_smul_map q' v ρ₀ Y).Y X =
      filtration_level_condition_bounded_filtration_map X (Y.Y A ⊞₂ residue_average ρ₀ fun o => residue_translate (A o) (-fiber_weight_transform v (lift (X o)))) := by
  rw [factor_data_apply v ρ₀ Y (uniform_trace_residue_translation v h)]
  have hb : (fun o => residue_translate (residue_translate (A o) (-fiber_weight_transform v (lift (X o)))) (fiber_weight_transform v (lift (X o)))) = A :=
    funext fun o => funext fun α => by simp [residue_translate]
  rw [hb]

end CongruenceMeasure

open CongruenceMeasure

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem square_corner_comparison (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) {Y Y' : Inv_100 w (∀ α, ZMod (q α))} {e : ℝ} (h : SquareCornerBounds Y Y' e) :
    SquareCornerBounds (eval2_pderiv_sum_smul_map q' v ρ₀ Y) (eval2_pderiv_sum_smul_map q' v ρ₀ Y') e := by
  intro X hX
  obtain ⟨U, hU, hUX⟩ := exists_independent_subset_rank_bound (∀ α, ZMod (q α)) hX.1
  have h_le_5808 : siegel_uniformization_1 (exi_114 X U) := uniform_pair_iff.mpr ⟨hX, hU, hUX.symm⟩
  have hA := FiniteMeasureModels.uniformization_right (trace_bound_residue_translate v h_le_5808)
  rw [factor_data_apply v ρ₀ Y h_le_5808, factor_data_apply v ρ₀ Y' h_le_5808]
  exact (ModularMeasures.dist_filtration_map_le_1 _ _ _).trans ((ModularMeasures.dist_add_right_le _ _ _).trans (h _ hA))

theorem analytic_bounds_coordinate_factor (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (Y : Inv_100 w (∀ α, ZMod (q α))) {S : ℝ}
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    dist_le_of_observable_family_close (eval2_pderiv_sum_smul_map q' v ρ₀ Y) S (2 * (r + ρ₀)) 0 := by
  intro X X' hX hX' τ h_le_4907 _ hτ
  obtain ⟨A, hA, h_le_5470⟩ := exists_independent_subset_rank_bound (∀ α, ZMod (q α)) (loc_pair_1 hX.1 hX'.1)
  have h_loc_12507 : siegel_uniformization_1 (exi_114 X A) := uniform_pair_iff.mpr
    ⟨hX, hA, (h_le_5470.mono (FiniteMeasureModels.random_variable_relation_refl A) (FiniteMeasureModels.observable_relation_prime_power_zero_one X X')).symm⟩
  have h_loc_7117 : siegel_uniformization_1 (exi_114 X' A) := uniform_pair_iff.mpr
    ⟨hX', hA, (h_le_5470.mono (FiniteMeasureModels.random_variable_relation_refl A) (FiniteMeasureModels.coordinate_pair_relation X X')).symm⟩
  have h_loc_24996 : ∀ Z : characteristic_locus → ∀ α, ZMod (q' α),
      observable_relation (fun o => residue_translate (A o) (-fiber_weight_transform v (lift (Z o)))) (exi_114 A Z) := fun Z ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    simp only [h1, h2]
  have hloc : ∀ Z : characteristic_locus → ∀ α, ZMod (q' α), Loc Z → Loc fun o => residue_translate (A o) (-fiber_weight_transform v (lift (Z o))) :=
    fun Z int_109 => loc_of_observable_relation (loc_pair_1 hA.1 int_109) (h_loc_24996 Z)
  have hfix : ∀ Z : characteristic_locus → ∀ α, ZMod (q' α), Loc Z →
      bou_100 (exi_114 A Z) (Y.Y A ⊞₂ residue_average ρ₀ fun o => residue_translate (A o) (-fiber_weight_transform v (lift (Z o)))) := fun Z int_109 =>
    ModularMeasures.exists_uniform_witt_bound_1 (bou_100.mono (Y.fix A hA) (FiniteMeasureModels.observable_relation_prime_power_zero_one A Z))
      (bou_100.mono (bounded_residue_weight_of_loc ρ₀ (hloc Z int_109)) (h_loc_24996 Z))
  rw [residue_lift_apply v ρ₀ Y h_loc_12507, residue_lift_apply v ρ₀ Y h_loc_7117,
    ← ModularMeasures.bounded_filtration_map_eq h_le_5470 (FiniteMeasureModels.observable_relation_prime_power_zero_one X X') (hfix X hX.1),
    ← ModularMeasures.bounded_filtration_map_eq h_le_5470 (FiniteMeasureModels.coordinate_pair_relation X X') (hfix X' hX'.1)]
  have h_loc_13512 : thi_100 (fun o => residue_translate (A o) (-fiber_weight_transform v (lift (X o))) ≠ residue_translate (A o) (-fiber_weight_transform v (lift (X' o))))
      ≤ τ := (locus_measure_mono fun o ho he => ho (by rw [he])).trans hτ
  have hd := residue_weight_distance_bound (w := w) ρ₀ (hloc X hX.1) (hloc X' hX'.1) h_le_4907 h_loc_13512 hS
  calc _ ≤ _ := ModularMeasures.dist_filtration_map_le_1 _ _ _
    _ ≤ _ := ModularMeasures.uniform_pair_bounded_comparison _ _ _
    _ ≤ 2 * ((r : ℝ) + ρ₀) * int_to_lex_product τ S := hd
    _ = 0 + 2 * ((r : ℝ) + ρ₀) * int_to_lex_product τ S := (zero_add _).symm

theorem finite_weight_family_estimate {S S₁ δ : ℝ} (hr : SeparatedScaleBounds S S₁ δ) (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ S₁)
    {σ : ℝ} (hσ : 1 ≤ σ) (h_loc_6297 : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {Y : Inv_100 w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 2 ≤ S₁)
    (hD : D + (r + 2) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : cartier_image_condition Y R D o) :
    cartier_image_condition (eval2_pderiv_sum_smul_map q' v ρ₀ Y) (R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 2)
      (D + (r + 2) * S₁ ^ 6 * Real.log S) (o + (2 * (r + ρ₀) + r + 3) * δ) := by
  have h0 : 0 ≤ S₁ ^ 6 * Real.log S :=
    mul_nonneg (pow_nonneg (by linarith [hr.power_lower_bound]) 6) (Real.log_nonneg (by linarith [hr.bound_refl]))
  have hpre := PeriodResidues.separated_scale_siegel_estimate (q' := q') hr v ρ₀ hρ hσ h_loc_6297 hH (by linarith) (by linarith) h
  refine cartier_image_condition_mono (cartier_image_push hr (by linarith) (by linarith) hpre) ?_ ?_ ?_
  · linarith [hr.inv_le_one_1]
  · linarith
  · linarith

theorem height_coordinate_factor_le (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (Y : Inv_100 w (∀ α, ZMod (q α))) :
    specialized_height_data (eval2_pderiv_sum_smul_map q' v ρ₀ Y) ≤ specialized_height_data Y := by
  obtain ⟨X, -, -, hX, -⟩ := finsupp_dual_coordinate_relation (∀ α, ZMod (q' α)) ∅
  obtain ⟨U, hU, hUX⟩ := exists_independent_subset_rank_bound (∀ α, ZMod (q α)) hX.1
  have h_le_5808 : siegel_uniformization_1 (exi_114 X U) := uniform_pair_iff.mpr ⟨hX, hU, hUX.symm⟩
  have hA := FiniteMeasureModels.uniformization_right (trace_bound_residue_translate v h_le_5808)
  rw [FiniteIndexData.siegel_value_eq_of_uniformization _ X hX, FiniteIndexData.siegel_value_eq_of_uniformization Y _ hA, factor_data_apply v ρ₀ Y h_le_5808]
  have hQ : filtration_level_condition_bounded_filtration_map X (residue_average (w := w) ρ₀ U) = 0 := by
    rw [bounded_filtration_map_projection hUX.symm (bounded_residue_weight_of_loc ρ₀ hU.1)]
    have hm := SiegelGeneratorStep.projector_value_le_add_dist (A := w.A) (residue_average ρ₀ U)
    rw [local_residue_weight_formula ρ₀ hU.1, abs_zero] at hm
    exact MetricCone.gauge_eq_zero_iff.mp (le_antisymm hm (MetricCone.matrix_norm_nonneg _))
  calc isi_100 (filtration_level_condition_bounded_filtration_map X (Y.Y _ ⊞₂ residue_average ρ₀ U)) = dist (filtration_level_condition_bounded_filtration_map X (Y.Y _ ⊞₂ residue_average ρ₀ U)) (filtration_level_condition_bounded_filtration_map X (residue_average ρ₀ U)) := by
        rw [hQ]; rfl
    _ ≤ dist (Y.Y _ ⊞₂ residue_average ρ₀ U) (residue_average ρ₀ U) := ModularMeasures.dist_filtration_map_le_1 _ _ _
    _ = isi_100 (Y.Y _) := by rw [MetricCone.binary_sum_comm, dist_comm, MetricCone.dist_add_right_1]

end ExtendedRiemannHypothesis_1.complex_period_condition
