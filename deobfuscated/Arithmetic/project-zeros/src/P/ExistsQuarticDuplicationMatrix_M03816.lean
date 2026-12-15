module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.ZeroMemPolarCone_M19271
public import P.ExistsUniformWeightPowerBound_M38826
public import P.FinsetSumMemCone_M52545
public import P.ApproximationExponentLe_M83637
public import P.SiegelUniformizationCompEquiv_M37323
public import P.BinarySumComm_M19347
public import P.MatrixBoundsOfEntrywiseApprox_M14974
public import P.LieRepresentationOfAdjointGeneration_M73837
public import P.HeightLeOfSumBounds_M10499

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_8

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q Q : ℕ} [NeZero q] [NeZero Q] {a : ℕ → ℝ → ℝ≥0}

theorem exists_quartic_duplication_matrix {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {q' : ℕ} [NeZero q'] {δ : ℝ}
    (h_loc_22210 : (100 : ℝ) ≤ sc.T) (he : 100 * sc.e * sc.T ≤ 1 / sc.T) (h_arg_11024 : Real.log Q ≤ sc.T / 2)
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q)
    (exh_100 : Real.log (Fintype.card (ZMod Q × Γ)) ≤ sc.T)
    (J : w.InvariantPairApproximation sc Q a) {ζ : ResidueCellEstimate w sc q a} {ζ' : ResidueCellEstimate w sc q' a} (hζ : ResidueMomentBounds ζ) (hζ' : ResidueMomentBounds ζ')
    {P : characteristic_locus → Γ} {X : characteristic_locus → ZMod q} {X' : characteristic_locus → ZMod q'} {B₁ B' : characteristic_locus → ZMod Q}
    (h_arg_8594 : siegel_uniformization_1 (exi_114 P X')) (h_le_5808 : siegel_uniformization_1 X) (h_loc_8274 : observable_relation X (exi_114 P X'))
    (h_loc_6468 : siegel_uniformization_1 B₁) (h_loc_18651 : Indep B₁ (exi_114 P X')) (h_loc_17058 : siegel_uniformization_1 B') (h_le_3040 : Indep B' (exi_114 P X'))
    (hU : valuation_of_directional_difference B₁ (exists_uniform_adjoint_residual_bound X) = valuation_of_directional_difference B' (exists_uniform_adjoint_residual_bound X'))
    (hδ : dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₁ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction P)
      (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B' ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction P) ≤ δ) :
    dist (ζ.Y X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction P) (ζ'.Y X' ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction P) ≤
      2 / sc.T + 2 * δ +
        √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) := by
  classical
  set W := w.A.toNormalizedMeasureAction with hW
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have prime_bound_le : 0 ≤ δ := le_trans dist_nonneg hδ
  have hP : siegel_uniformization_1 P := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_arg_8594
  have hX' : siegel_uniformization_1 X' := FiniteMeasureModels.uniformization_right h_arg_8594
  have h_loc_22963 : Indep P X' := ((uniform_pair_iff).1 h_arg_8594).2.2
  have h_loc_2729 : siegel_uniformization_1 fun o => (B₁ o, X o) :=
    (uniform_pair_iff).2 ⟨h_loc_6468, h_le_5808, Indep.mono h_loc_18651 (FiniteMeasureModels.random_variable_relation_refl _) h_loc_8274⟩
  have h_loc_3236 : siegel_uniformization_1 fun o => (B' o, X' o) :=
    (uniform_pair_iff).2 ⟨h_loc_17058, hX', Indep.mono h_le_3040 (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.coordinate_pair_relation P X')⟩
  have h1 := ζ.cell Q hQ h_arg_11024 J B₁ X h_loc_2729
  have h2 := ζ'.cell Q hQ' h_arg_11024 J B' X' h_loc_3236
  rw [hU] at h1
  set U : characteristic_locus → ZMod Q := valuation_of_directional_difference B' (exists_uniform_adjoint_residual_bound X') with h_arg_9403
  have h_loc_10167 : observable_relation U (exi_114 B' X') := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [U, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound, h1, h2]
  have h_loc_21994 : Indep B' X' := ((uniform_pair_iff).1 h_loc_3236).2.2
  have h_loc_12483 : siegel_uniformization_1 U :=
    (Indep.finite_polynomial_system_estimate h_loc_17058 h_loc_21994 fun x : ZMod q' => Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have h_loc_3635 : Indep (exi_114 B' X') P := by
    have h0 : Indep B' (exi_114 X' P) := Indep.mono h_le_3040 (FiniteMeasureModels.random_variable_relation_refl _) (by
      intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      simp only [exi_114, h1, h2])
    exact (Indep.indep_pair_reassoc h0 h_loc_22963.symm).1
  have h_le_1128 : Indep U P := Indep.mono h_loc_3635 h_loc_10167 (FiniteMeasureModels.random_variable_relation_refl _)
  have h_loc_3279 : Indep B₁ P := Indep.mono h_loc_18651 (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.observable_relation_prime_power_zero_one P X')
  have h_loc_24924 : Indep B' P := Indep.mono h_le_3040 (FiniteMeasureModels.random_variable_relation_refl _) (FiniteMeasureModels.observable_relation_prime_power_zero_one P X')
  have h_loc_10431 : Indep X B₁ := Indep.mono h_loc_18651.symm h_loc_8274 (FiniteMeasureModels.random_variable_relation_refl _)
  have h_loc_20838 : Indep X' B' := h_loc_21994.symm
  have h_loc_14382 : bou_100 (exi_114 P X') (ζ.Y X) := bounded_parameter_of_observable_relation h_loc_8274 (ζ.fix X h_le_5808)
  have semiring_polynomial : bou_100 P (witt_lift_matrix_condition W P) := bounded_parameter_set_of_loc hP.1
  have h_loc_17136 : bou_100 (exi_114 P X') (witt_lift_matrix_condition W P) := bounded_parameter_of_observable_relation (FiniteMeasureModels.observable_relation_prime_power_zero_one P X') semiring_polynomial
  have h_loc_5315 : bou_100 (exi_114 P X') (ζ'.Y X') := bounded_parameter_of_observable_relation (FiniteMeasureModels.coordinate_pair_relation P X') (ζ'.fix X' hX')
  have h_loc_17470 : bou_100 B₁ (witt_lift_matrix_condition W B₁) := bounded_parameter_set_of_loc h_loc_6468.1
  have h_loc_13100 : bou_100 B' (witt_lift_matrix_condition W B') := bounded_parameter_set_of_loc h_loc_17058.1
  have h_loc_24993 : bou_100 (exi_114 B' X') (J.Y U) := bounded_parameter_of_observable_relation h_loc_10167 (J.fix U h_loc_12483)
  have h_loc_21526 : bou_100 (exi_114 B' X') (witt_lift_matrix_condition W B') := bounded_parameter_of_observable_relation (FiniteMeasureModels.observable_relation_prime_power_zero_one B' X') h_loc_13100
  have h_loc_1313 : (ζ.Y X).mul_volume_ball_le_lintegral_of_circle_average = 0 := ζ.mean X h_le_5808
  have h_loc_14610 : (ζ'.Y X').mul_volume_ball_le_lintegral_of_circle_average = 0 := ζ'.mean X' hX'
  have h_mem_952 : (J.Y U).mul_volume_ball_le_lintegral_of_circle_average = 0 := J.mean U h_loc_12483
  have mZ : (witt_lift_matrix_condition W P).mul_volume_ball_le_lintegral_of_circle_average = 0 := projection_coloring_eq_zero_2 P hP.1
  have h_loc_9378 : (witt_lift_matrix_condition W B').mul_volume_ball_le_lintegral_of_circle_average = 0 := projection_coloring_eq_zero_2 B' h_loc_17058.1
  have nN : ∀ y : w.A.M.F, y.mul_volume_ball_le_lintegral_of_circle_average = 0 → mem_polar_cone_1 y := fun y h => mem_polar_cone_of_action_eq_zero h
  have h_loc_3289 : ∀ x y : w.A.M.F, (x ⊞₂ y).mul_volume_ball_le_lintegral_of_circle_average = x.mul_volume_ball_le_lintegral_of_circle_average + y.mul_volume_ball_le_lintegral_of_circle_average := fun x y => Mri_100.filtration_sum_projection x y
  have h_loc_18933 := nN _ h_loc_1313
  have h_loc_20720 := nN _ h_loc_14610
  have h_loc_25182 := nN _ h_mem_952
  have iZ := nN _ mZ
  have iB' := nN _ h_loc_9378
  have ist_101 : mem_polar_cone_1 (ζ.Y X ⊞₂ witt_lift_matrix_condition W P) := nN _ (by rw [h_loc_3289, h_loc_1313, mZ]; ring)
  have ite_101 : mem_polar_cone_1 (ζ'.Y X' ⊞₂ witt_lift_matrix_condition W P) := nN _ (by rw [h_loc_3289, h_loc_14610, mZ]; ring)
  have one_le_secondary_scale : mem_polar_cone_1 ((ζ.Y X ⊞₂ witt_lift_matrix_condition W P) ⊞₂ (ζ'.Y X' ⊞₂ witt_lift_matrix_condition W P)) :=
    nN _ (by rw [h_loc_3289, h_loc_3289, h_loc_3289, h_loc_1313, h_loc_14610, mZ]; ring)
  have h_loc_9262 : mem_polar_cone_1 (J.Y U ⊞₂ witt_lift_matrix_condition W B') := nN _ (by rw [h_loc_3289, h_mem_952, h_loc_9378]; ring)
  have h_loc_23010 : mem_polar_cone_1 (J.Y U ⊞₂ 0) := by rw [box_zero_eq_top]; exact h_loc_25182
  have i0 : mem_polar_cone_1 (0 : w.A.M.F) := nN _ (by rw [Mri_100.projection_eq_zero_of_galois])
  have h_loc_10080 : Indep (exi_114 P X') B₁ := h_loc_18651.symm
  have h_le_4959 : Indep (exi_114 P X') B' := h_le_3040.symm
  have exists_symplectic_action_with_shift := polar_cone_of_indep (W := W) h_loc_10080 ist_101 ite_101 one_le_secondary_scale (ModularMeasures.exists_uniform_witt_bound_1 h_loc_14382 h_loc_17136) (ModularMeasures.exists_uniform_witt_bound_1 h_loc_5315 h_loc_17136) h_loc_17470 h_loc_17470
  have N2 := (polar_cone_of_indep (W := W) h_loc_10080 h_loc_18933 iZ ist_101 h_loc_14382 h_loc_17136 h_loc_17470 (ProjectiveKobayashiChain.bounded_parameter_set_at_zero B₁)).2.2
  have integral_block_form := polar_cone_of_indep (W := W) h_loc_3635 h_loc_25182 iB' h_loc_9262 h_loc_24993 h_loc_21526 (ProjectiveKobayashiChain.bounded_parameter_set_at_zero P) semiring_polynomial
  have dedekind_model_condition_3 := (polar_cone_of_indep (W := W) h_le_4959 h_loc_20720 iZ ite_101 h_loc_5315 h_loc_17136 h_loc_13100 (ProjectiveKobayashiChain.bounded_parameter_set_at_zero B')).2.2
  have exists_local_siegel_curve_relations := (polar_cone_of_indep (W := W) h_le_4959 h_loc_20720 iZ ite_101 h_loc_5315 h_loc_17136 (ProjectiveKobayashiChain.bounded_parameter_set_at_zero B') h_loc_13100).2.2
  have HomogeneousPresentation := (polar_cone_of_indep (W := W) h_loc_10080 h_loc_20720 iZ ite_101 h_loc_5315 h_loc_17136 (ProjectiveKobayashiChain.bounded_parameter_set_at_zero B₁) h_loc_17470).2.2
  have local_section_continuity_condition := (polar_cone_of_indep (W := W) h_le_1128 h_loc_25182 i0 h_loc_23010 (J.fix U h_loc_12483) (ProjectiveKobayashiChain.bounded_parameter_set_at_zero U) (ProjectiveKobayashiChain.bounded_parameter_set_at_zero P) semiring_polynomial).2.1
  simp only [box_zero_eq_top, zero_box_add_1] at N2 integral_block_form dedekind_model_condition_3 exists_local_siegel_curve_relations HomogeneousPresentation local_section_continuity_condition
  rw [dist_self] at exists_symplectic_action_with_shift
  have h_loc_24945 : matrix_family_bilinear_form (J.Y U) (witt_lift_matrix_condition W P) = 0 := by rw [local_section_continuity_condition, bilinear_form_zero_left, bilinear_form_zero_right]; ring
  have h_loc_2800 : matrix_family_bilinear_form (J.Y U) (witt_lift_matrix_condition W B' ⊞₂ witt_lift_matrix_condition W P) = matrix_family_bilinear_form (J.Y U) (witt_lift_matrix_condition W B') := by
    rw [integral_block_form.2.1, bilinear_form_zero_left]; ring
  have h_exists_25 := J.abs_sq_sub_profile_le w h_loc_12483
  have h_le_7274 := J.exists_uniform_weight_power_bound w h_loc_12483
  have h_loc_9076 := hζ.norm_sq_eq_step_sum X h_le_5808
  have h_loc_23107 := hζ'.norm_sq_eq_step_sum X' hX'
  have h_mem_2404 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_loc_22210
  have h_le_7390 : 2 * √sc.T ≤ 2 * √(2 * sc.T) := by gcongr; linarith
  have h_le_7863 : (2 * √(2 * sc.T)) ^ 2 = 8 * sc.T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hJ2 : isi_100 (J.Y U) ^ 2 ≤ 4 * sc.T := by
    have := pow_le_pow_left₀ (matrix_norm_nonneg _) h_le_7274 2
    rw [mul_pow, Real.sq_sqrt adj_101.le] at this
    linarith
  have h_mem_733 : isi_100 (J.Y U) ≤ 2 * √(2 * sc.T) := h_le_7274.trans h_le_7390
  have h_le_3955 : isi_100 (ζ.Y X) ≤ 2 * √(2 * sc.T) := by
    have : isi_100 (ζ.Y X) ^ 2 ≤ (2 * √(2 * sc.T)) ^ 2 := by
      rw [h_le_7863]
      have a1 := abs_le.1 h_exists_25
      have a2 := abs_le.1 h_loc_9076
      linarith
    exact (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (by positivity) two_ne_zero).1 this
  have h_le_105 : isi_100 (ζ'.Y X') ≤ 2 * √(2 * sc.T) := by
    have : isi_100 (ζ'.Y X') ^ 2 ≤ (2 * √(2 * sc.T)) ^ 2 := by
      rw [h_le_7863]
      have a1 := abs_le.1 h_exists_25
      have a2 := abs_le.1 h_loc_23107
      linarith
    exact (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (by positivity) two_ne_zero).1 this
  have hn1 : |isi_100 (J.Y U) ^ 2 - isi_100 (ζ.Y X) ^ 2| ≤ 2 / sc.T := by
    have a1 := abs_le.1 h_exists_25
    have a2 := abs_le.1 h_loc_9076
    have h_loc_20011 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, h_loc_20011]
    constructor <;> linarith
  have hn2 : |isi_100 (J.Y U) ^ 2 - isi_100 (ζ'.Y X') ^ 2| ≤ 2 / sc.T := by
    have a1 := abs_le.1 h_exists_25
    have a2 := abs_le.1 h_loc_23107
    have h_loc_20011 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, h_loc_20011]
    constructor <;> linarith
  have h_loc_2650 : ∀ V : characteristic_locus → ZMod Q, Loc V → H V ≤ 2 * sc.T := fun V hV =>
    (Ari_102.number_field_zeta_condition.ResidueDistributions.entropy_le_log_card hV).trans (by rw [ZMod.card]; linarith)
  have maximal_valuation_difference := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.fixed_parameter_height_bound W h_loc_6468.1 h_le_5808.1 h_loc_10431 h_mem_952 h_loc_1313 h_loc_18933 (ζ.fix X h_le_5808) (h_loc_2650 B₁ h_loc_6468.1) h_mem_733 h_le_3955 h1 hn1
  have has_prescribed_valuation_weights_1 := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.fixed_parameter_height_bound W h_loc_17058.1 hX'.1 h_loc_20838 h_mem_952 h_loc_14610 h_loc_20720 (ζ'.fix X' hX') (h_loc_2650 B' h_loc_17058.1) h_mem_733 h_le_105
    h2 hn2
  have h_loc_21490 := (independent_sum_and_orthogonality (W := W) h_loc_3279).1
  have h_loc_22554 := (independent_sum_and_orthogonality (W := W) h_loc_24924).1
  have h_loc_23370 : siegel_uniformization_1 (exi_114 B' P) := (uniform_pair_iff).2 ⟨h_loc_17058, hP, h_loc_24924⟩
  have h_loc_8189 : siegel_uniformization_1 (exi_114 B₁ P) := (uniform_pair_iff).2 ⟨h_loc_6468, hP, h_loc_3279⟩
  have h_loc_12930 : ∀ V : characteristic_locus → ZMod Q, Loc (exi_114 V P) → isi_100 (witt_lift_matrix_condition W (exi_114 V P)) ≤ √sc.T := by
    intro V hV
    rw [Real.le_sqrt (matrix_norm_nonneg _) adj_101.le, local_value_sq_eq hV]
    exact (Ari_102.number_field_zeta_condition.ResidueDistributions.entropy_le_log_card hV).trans exh_100
  have h_le_4140 : isi_100 (witt_lift_matrix_condition W B₁ ⊞₂ witt_lift_matrix_condition W P) ≤ √sc.T := by rw [← h_loc_21490]; exact h_loc_12930 B₁ h_loc_8189.1
  have h_le_6398 : isi_100 (witt_lift_matrix_condition W B' ⊞₂ witt_lift_matrix_condition W P) ≤ √sc.T := by rw [← h_loc_22554]; exact h_loc_12930 B' h_loc_23370.1
  have h_loc_19360 := weighted_pairing_polarization (J.Y U) (witt_lift_matrix_condition W B₁ ⊞₂ witt_lift_matrix_condition W P) (witt_lift_matrix_condition W B' ⊞₂ witt_lift_matrix_condition W P)
  have hΔ : matrix_family_bilinear_form (J.Y U) (witt_lift_matrix_condition W B₁ ⊞₂ witt_lift_matrix_condition W P) - matrix_family_bilinear_form (J.Y U) (witt_lift_matrix_condition W B' ⊞₂ witt_lift_matrix_condition W P) ≤ δ * (6 * √sc.T) := by
    have hfac : 2 * isi_100 (J.Y U) + isi_100 (witt_lift_matrix_condition W B₁ ⊞₂ witt_lift_matrix_condition W P) + isi_100 (witt_lift_matrix_condition W B' ⊞₂ witt_lift_matrix_condition W P) ≤ 6 * √sc.T := by
      linarith
    have h_le_6572 : 0 ≤ 2 * isi_100 (J.Y U) + isi_100 (witt_lift_matrix_condition W B₁ ⊞₂ witt_lift_matrix_condition W P) + isi_100 (witt_lift_matrix_condition W B' ⊞₂ witt_lift_matrix_condition W P) := by
      have := matrix_norm_nonneg (J.Y U)
      have := matrix_norm_nonneg (witt_lift_matrix_condition W B₁ ⊞₂ witt_lift_matrix_condition W P)
      have := matrix_norm_nonneg (witt_lift_matrix_condition W B' ⊞₂ witt_lift_matrix_condition W P)
      linarith
    exact h_loc_19360.trans (mul_le_mul hδ hfac h_le_6572 prime_bound_le)
  have hreg := bilinear_additivity_defect (J.Y U) (witt_lift_matrix_condition W B₁) (witt_lift_matrix_condition W P)
  have h_loc_14327 := abs_le.1 maximal_valuation_difference
  have h_loc_21081 := abs_le.1 has_prescribed_valuation_weights_1
  have rea_104 : dist ((J.Y U ⊞₂ witt_lift_matrix_condition W B₁) ⊞₂ witt_lift_matrix_condition W P) (J.Y U ⊞₂ (witt_lift_matrix_condition W B₁ ⊞₂ witt_lift_matrix_condition W P)) ^ 2 ≤
      2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T)) := by
    rw [h_loc_2800] at hΔ
    linarith [h_loc_14327.1, h_loc_21081.2, h_loc_24945]
  have hr : dist ((J.Y U ⊞₂ witt_lift_matrix_condition W B₁) ⊞₂ witt_lift_matrix_condition W P) (J.Y U ⊞₂ (witt_lift_matrix_condition W B₁ ⊞₂ witt_lift_matrix_condition W P)) ≤
      √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt rea_104)
  have h_le_3884 : dist ((ζ.Y X ⊞₂ witt_lift_matrix_condition W B₁) ⊞₂ witt_lift_matrix_condition W P) ((J.Y U ⊞₂ witt_lift_matrix_condition W B₁) ⊞₂ witt_lift_matrix_condition W P) ≤ 1 / sc.T := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    exact h1
  have h_le_3320 : dist (J.Y U ⊞₂ (witt_lift_matrix_condition W B₁ ⊞₂ witt_lift_matrix_condition W P)) (J.Y U ⊞₂ (witt_lift_matrix_condition W B' ⊞₂ witt_lift_matrix_condition W P)) ≤ δ := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact hδ
  have h_le_672 : dist ((J.Y U ⊞₂ witt_lift_matrix_condition W B') ⊞₂ witt_lift_matrix_condition W P) ((ζ'.Y X' ⊞₂ witt_lift_matrix_condition W B') ⊞₂ witt_lift_matrix_condition W P) ≤ 1 / sc.T := by
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2
  have h_le_1730 : dist ((ζ'.Y X' ⊞₂ witt_lift_matrix_condition W P) ⊞₂ witt_lift_matrix_condition W B') ((ζ'.Y X' ⊞₂ witt_lift_matrix_condition W P) ⊞₂ witt_lift_matrix_condition W B₁) ≤ δ := by
    rw [← exists_local_siegel_curve_relations, ← HomogeneousPresentation]
    refine (dist_translate_scaled_sum _ _ _ _).trans ?_
    rw [dist_self, zero_add, binary_sum_comm (witt_lift_matrix_condition W P) (witt_lift_matrix_condition W B'), binary_sum_comm (witt_lift_matrix_condition W P) (witt_lift_matrix_condition W B₁), dist_comm]
    exact hδ
  have h_le_3987 : dist ((ζ.Y X ⊞₂ witt_lift_matrix_condition W P) ⊞₂ witt_lift_matrix_condition W B₁) ((ζ'.Y X' ⊞₂ witt_lift_matrix_condition W P) ⊞₂ witt_lift_matrix_condition W B₁) ≤
      2 / sc.T + 2 * δ +
        √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) := by
    rw [← N2]
    have t1 := dist_triangle ((ζ.Y X ⊞₂ witt_lift_matrix_condition W B₁) ⊞₂ witt_lift_matrix_condition W P) ((J.Y U ⊞₂ witt_lift_matrix_condition W B₁) ⊞₂ witt_lift_matrix_condition W P)
      ((ζ'.Y X' ⊞₂ witt_lift_matrix_condition W P) ⊞₂ witt_lift_matrix_condition W B₁)
    have t2 := dist_triangle ((J.Y U ⊞₂ witt_lift_matrix_condition W B₁) ⊞₂ witt_lift_matrix_condition W P) (J.Y U ⊞₂ (witt_lift_matrix_condition W B₁ ⊞₂ witt_lift_matrix_condition W P))
      ((ζ'.Y X' ⊞₂ witt_lift_matrix_condition W P) ⊞₂ witt_lift_matrix_condition W B₁)
    have matrix_submodule_bound_combined := dist_triangle (J.Y U ⊞₂ (witt_lift_matrix_condition W B₁ ⊞₂ witt_lift_matrix_condition W P)) (J.Y U ⊞₂ (witt_lift_matrix_condition W B' ⊞₂ witt_lift_matrix_condition W P))
      ((ζ'.Y X' ⊞₂ witt_lift_matrix_condition W P) ⊞₂ witt_lift_matrix_condition W B₁)
    have integral_base_of_positive_level := dist_triangle ((J.Y U ⊞₂ witt_lift_matrix_condition W B') ⊞₂ witt_lift_matrix_condition W P) ((ζ'.Y X' ⊞₂ witt_lift_matrix_condition W B') ⊞₂ witt_lift_matrix_condition W P)
      ((ζ'.Y X' ⊞₂ witt_lift_matrix_condition W P) ⊞₂ witt_lift_matrix_condition W B₁)
    rw [integral_block_form.2.2] at matrix_submodule_bound_combined h_le_3320
    rw [dedekind_model_condition_3] at integral_base_of_positive_level h_le_672
    rw [show 2 / sc.T + 2 * δ = 1 / sc.T + δ + 1 / sc.T + δ by ring]
    linarith
  have hd := dist_nonneg (x := ζ.Y X ⊞₂ witt_lift_matrix_condition W P) (y := ζ'.Y X' ⊞₂ witt_lift_matrix_condition W P)
  have hd' := dist_nonneg (x := (ζ.Y X ⊞₂ witt_lift_matrix_condition W P) ⊞₂ witt_lift_matrix_condition W B₁) (y := (ζ'.Y X' ⊞₂ witt_lift_matrix_condition W P) ⊞₂ witt_lift_matrix_condition W B₁)
  have hsq : dist (ζ.Y X ⊞₂ witt_lift_matrix_condition W P) (ζ'.Y X' ⊞₂ witt_lift_matrix_condition W P) ^ 2 ≤
      dist ((ζ.Y X ⊞₂ witt_lift_matrix_condition W P) ⊞₂ witt_lift_matrix_condition W B₁) ((ζ'.Y X' ⊞₂ witt_lift_matrix_condition W P) ⊞₂ witt_lift_matrix_condition W B₁) ^ 2 := by
    exact le_of_eq (by rw [exists_symplectic_action_with_shift.1]; ring)
  exact ((pow_le_pow_iff_left₀ hd hd' two_ne_zero).1 hsq).trans h_le_3987

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularMeasure_8
