module

public import P.WeightSequenceData_M83083
public import P.UniformizationOfEncodingBounds_M69489
public import P.BilinearFormLowerBound_M42036
public import P.ValuationMatrixLeSqrt_M33990
public import P.DistSumLeSumDist_M63940
public import P.FieldTowerDerivationPropertyOfUniformi_M38292
public import P.DistNormalizeLeOfZero_M88122
public import P.Place_M18843
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_6.NumberFieldDistribution_5
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_witt_weight_bound : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.WeightSequenceData,
    F.B.mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ isi_100 F.B ≤ E.Z ∧ (witt_lift_matrix_condition E.w.W F.X.V).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ isi_100 (witt_lift_matrix_condition E.w.W F.X.V) ≤ E.Z ^ 3 ∧
      dist (E.S.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) ProjectiveKobayashiChain.o ≤ E.g.β * E.Z ^ 6 ∧ -(E.sc.e * E.sc.T ^ 2) ≤ matrix_family_bilinear_form F.B (witt_lift_matrix_condition E.w.W F.X.V) := by
  obtain ⟨c₀, hc₀⟩ := exists_uniform_different_bound_1 (L := L)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have h_loc_16118 : E.AffineRelationSystem c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.nat_matrix_to_real := (le_max_right _ _).trans hE.1
  have int_109 := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) int_109
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos map_zeta_ratio
  have hZT : E.Z ^ 3 ≤ E.sc.T := (pow_le_pow_right₀ map_zeta_ratio (le_max_right c₀ 3)).trans hE.2.1
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
  have sq_le : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun hx hy h => by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hx, Real.sqrt_sq hy] at this
  have h_loc_24654 : ∀ n : ℕ, √(E.Z ^ (2 * n)) = E.Z ^ n := fun n => by
    rw [pow_mul', Real.sqrt_sq (pow_nonneg h_diff.le n)]
  have h_loc_572 : siegel_uniformization_1 (exi_114 F.X.indexed_characteristic_locus F.X.V) := by
    let f : mem_of_coordinate_extension E.w.D F.S.Ω × mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform × ((j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) →+ mem_of_coordinate_extension E.w.D F.S.Ω × mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform :=
      (AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)
    have hf : Function.Surjective f := by
      rintro ⟨x, v⟩
      exact ⟨(x, v, 0, 0), rfl⟩
    exact siegel_uniformization_1.comp F.X.eventually_norm_sub_fderiv_le_second_variable (prime_condition_of_surjective f hf)
  have h_loc_23015 : siegel_uniformization_1 F.X.indexed_characteristic_locus := (uniform_pair_iff.mp h_loc_572).1
  have hV : siegel_uniformization_1 F.X.V := (uniform_pair_iff.mp h_loc_572).2.1
  have h_loc_24386 : siegel_uniformization_1 (F.X.X 0) := by
    have h := F.X.uniformization_of_basis_images 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → mem_of_coordinate_extension E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → mem_of_coordinate_extension E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) →+
        mem_of_coordinate_extension E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => mem_of_coordinate_extension E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => mem_of_coordinate_extension E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => mem_of_coordinate_extension E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact siegel_uniformization_1.comp h (prime_condition_of_surjective g hg)
  have hmem : (F.B, F.B) ∈ finite_ball_pairs E.ℛ E.g :=
    ⟨F.m, F.S.N 0, inferInstance, _, _, F.X.X 0, F.exists_uniform_encoding_bounds.1, F.exists_uniform_encoding_bounds.2.1, F.exists_uniform_encoding_bounds.2.2.2.1,
      F.exists_uniform_encoding_bounds.2.2.2.1, F.exists_uniform_encoding_bounds.2.2.2.2, h_loc_24386, rfl⟩
  have weight_le : F.B.mul_volume_ball_le_lintegral_of_circle_average = 0 := (E.indep.size _ _ hmem).1.1
  have h_le_952 : isi_100 F.B ≤ E.Z :=
    sq_le (matrix_norm_nonneg _) h_diff.le (hc₀ E h_loc_16118 F.m (F.S.N 0) (E.frame_vanishing_and_independence F.v) (F.X.X 0) F.exists_uniform_encoding_bounds h_loc_24386)
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.five_le_of_matrix_bound
  have h_loc_19178 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_loc_24871 : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos h_diff
  have h_le_5478 : 0 ≤ Real.log E.Z := Real.log_nonneg map_zeta_ratio
  have h_loc_19944 : (F.S.weighted_residue_transform : ℝ) ≤ (E.top : ℝ) := by
    have h1 : F.S.weighted_residue_transform ≤ F.S.N 0 := by
      rw [Local_1.ResidueConfigurations_1.rational_scale_bound.count_zero_eq]
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
    have h2 : F.S.N 0 ≤ E.top :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.top_le
    exact_mod_cast h1.trans h2
  have h_loc_15000 : (Fintype.card E.w.D : ℝ) * Real.log F.S.weighted_residue_transform ≤ E.Z ^ 6 := by
    have h_loc_4041 : (0 : ℝ) < F.S.weighted_residue_transform := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
      rw [BlowupSequenceOpenCover.top, Nat.cast_pow, Real.log_pow]
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hl : Real.log F.S.weighted_residue_transform ≤ Real.log (E.top : ℝ) := Real.log_le_log h_loc_4041 h_loc_19944
    have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have h_loc_11775 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.weighted_residue_transform
        ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
      _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
          mul_le_mul hceil h_loc_19178 (mul_nonneg hD0 h_loc_11775) (by positivity)
      _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left h_loc_24871 (by positivity)
      _ ≤ E.Z ^ 6 := by
          have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ map_zeta_ratio (by norm_num)
          have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
          rw [e]; linarith
  have h_mem_291 : (witt_lift_matrix_condition E.w.W F.X.V).mul_volume_ball_le_lintegral_of_circle_average = 0 := (E.w.W.eventual_residue_invariants (eventual_residue_model_of_local hV.1)).1
  have hVn : isi_100 (witt_lift_matrix_condition E.w.W F.X.V) ≤ E.Z ^ 3 := by
    have h : isi_100 (witt_lift_matrix_condition E.w.W F.X.V) ≤ √(E.Z ^ (2 * 3)) := com_125.Field.Quantitative_1.GaloisExtension_5.valuation_matrix_le_sqrt E.w hV id h_loc_15000
    rwa [h_loc_24654] at h
  have analytic_continuity_21 : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h1 : Fintype.card E.w.D < 2 ^ Fintype.card E.w.D := Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast le_trans (by norm_num) E.five_le_of_matrix_bound) _
    have h3 : (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast h1.le
    exact h3.trans (h2.trans E.pow_le)
  have h_loc_24634 : (Fintype.card E.w.D : ℝ) * Real.log F.S.Ω ≤ E.Z ^ (2 * 2) := by
    have h_loc_5753 : (1 : ℝ) ≤ F.S.Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    have h_le_6670 : (1 : ℝ) ≤ (E.Υ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    have h_loc_14638 : (F.S.Ω : ℝ) ≤ 2 * Real.exp (E.Z ^ 2) := le_trans (le_mul_of_one_le_right (by linarith) h_le_6670) F.omega_mul_upsilon_le_exp
    have exh_100 : Real.log F.S.Ω ≤ E.Z ^ 2 + 1 := by
      have h := Real.log_le_log (by linarith) h_loc_14638
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
    have hlo_200 : 0 ≤ Real.log F.S.Ω := Real.log_nonneg h_loc_5753
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.Ω ≤ E.Z * (E.Z ^ 2 + 1) :=
          mul_le_mul analytic_continuity_21 exh_100 hlo_200 h_diff.le
      _ ≤ E.Z ^ (2 * 2) := by
          have h3 : E.Z ≤ E.Z ^ 3 := le_self_pow₀ map_zeta_ratio (by norm_num)
          have e : E.Z ^ (2 * 2) = E.Z * E.Z ^ 3 := by ring
          have e2 : E.Z * (E.Z ^ 2 + 1) = E.Z ^ 3 + E.Z := by ring
          rw [e, e2]
          nlinarith [mul_le_mul_of_nonneg_right int_109 (pow_nonneg h_diff.le 3)]
  have h_loc_17884 : ∀ j, isi_100 (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) F.X.indexed_characteristic_locus)) ≤ E.Z ^ 2 := fun j => by
    have h : isi_100 (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) F.X.indexed_characteristic_locus)) ≤ √(E.Z ^ (2 * 2)) :=
      com_125.Field.Quantitative_1.GaloisExtension_5.valuation_matrix_le_sqrt E.w h_loc_23015
        (fun x => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ (j + 1)) (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) x)) h_loc_24634
    rwa [h_loc_24654] at h
  have h_le_6533 : 0 ≤ F.σ 0 := by
    have h := F.scale_witness (Nat.zero_le F.r)
    rw [F.finite_matrix_identity_3 F.r le_rfl] at h
    exact h
  have hPi : isi_100 (E.scaled_coordinate_measure F.σ F.r F.X.indexed_characteristic_locus) ≤ F.σ 0 * E.Z ^ 2 := by
    unfold BlowupSequenceOpenCover.scaled_coordinate_measure
    refine (com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasure_13.size_sum_le_sum_size _ _).trans ?_
    have hsum : ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) = F.σ 0 := by
      rw [Finset.sum_range_sub' F.σ F.r, F.finite_matrix_identity_3 F.r le_rfl, sub_zero]
    calc ∑ j ∈ Finset.range F.r, isi_100 ((F.σ j - F.σ (j + 1)).toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) F.X.indexed_characteristic_locus))
        ≤ ∑ j ∈ Finset.range F.r, (F.σ j - F.σ (j + 1)) * E.Z ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hdj : 0 ≤ F.σ j - F.σ (j + 1) := sub_nonneg.mpr (F.scale_witness (Nat.le_succ j))
          rw [MetricCone.gauss_valuation_smul, Real.coe_toNNReal _ hdj]
          exact mul_le_mul_of_nonneg_left (h_loc_17884 j) hdj
      _ = F.σ 0 * E.Z ^ 2 := by rw [← Finset.sum_mul, hsum]
  have h_le_5221 : isi_100 F.lagrange_numerator ≤ E.g.β * E.Z ^ 6 := by
    have h1 : isi_100 F.lagrange_numerator ≤ isi_100 (E.scaled_coordinate_measure F.σ F.r F.X.indexed_characteristic_locus) + isi_100 ((F.σ 0).toNNReal • witt_lift_matrix_condition E.w.W F.X.V) :=
      Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting.uniformization_weighted_bound (E.scaled_coordinate_measure F.σ F.r F.X.indexed_characteristic_locus) ((F.σ 0).toNNReal • witt_lift_matrix_condition E.w.W F.X.V)
    rw [MetricCone.gauss_valuation_smul, Real.coe_toNNReal _ h_le_6533] at h1
    have h_loc_8049 := F.sigma_le_beta_mul_z 0
    have h_le_3042 : E.Z ^ 2 ≤ E.Z ^ 3 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)
    have h2 : F.σ 0 * E.Z ^ 2 + F.σ 0 * E.Z ^ 3 ≤ 2 * (E.g.β * E.Z) * E.Z ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left h_le_3042 h_le_6533, mul_le_mul_of_nonneg_right h_loc_8049 (pow_nonneg h_diff.le 3)]
    have h3 : 2 * (E.g.β * E.Z) * E.Z ^ 3 ≤ E.g.β * E.Z ^ 6 := by
      have e : 2 * (E.g.β * E.Z) * E.Z ^ 3 = E.g.β * (2 * E.Z ^ 4) := by ring
      have eval_zero_combination_eq_sq : E.Z ^ 6 = E.Z ^ 4 * E.Z ^ 2 := by ring
      rw [e, eval_zero_combination_eq_sq]
      apply mul_le_mul_of_nonneg_left _ h_ne_zero_1056.le
      nlinarith [pow_pos h_diff 4]
    linarith [mul_le_mul_of_nonneg_left hVn h_le_6533]
  have hno : dist (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent F.lagrange_numerator) ProjectiveKobayashiChain.o ≤ isi_100 F.lagrange_numerator := by
    have h1 := (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties F.lagrange_numerator 0).1
    rw [E.S.exists_alg_closed_valuation_extension.valuation_transform_zero] at h1
    exact h1.trans (Mri_100.dist_normalize_le_of_zero E.S.exists_alg_closed_valuation_extension.pairing_singleton_eq_integral _ _)
  have h_le_7447 : E.Z ^ 6 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (pow_nonneg h_diff.le 3) hZT 2
  have analytic_polynomial_condition_94 : H F.X.V ≤ E.sc.T ^ 2 := by
    rw [hV.H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    linarith
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hcR
  have h_loc_14658 : ExtendedRiemannHypothesis_1.SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m (E.frame_vanishing_and_independence F.v) :=
    ⟨F.exists_uniform_encoding_bounds.1, F.exists_uniform_encoding_bounds.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, F.exists_uniform_encoding_bounds.2.2.2.1⟩
  have hip : -(E.sc.e * E.sc.T ^ 2) ≤ matrix_family_bilinear_form F.B (witt_lift_matrix_condition E.w.W F.X.V) :=
    ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bilinear_form_lower_bound_1 E.ℛ hc1 h_loc_14658 F.exists_uniform_encoding_bounds.2.2.2.2 h_loc_24386 hV.1 analytic_polynomial_condition_94
  exact ⟨weight_le, h_le_952, h_mem_291, hVn, hno.trans h_le_5221, hip⟩

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_6.NumberFieldDistribution_5

end
