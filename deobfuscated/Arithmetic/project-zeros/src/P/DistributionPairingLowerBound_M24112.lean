module

public import P.IntegralMatrixRealization_M20465
public import P.WeightedSumOnCountFibre_M75290
public import P.BilinearFormLowerBound_M42036
public import P.ExistsAffineErrorExponent_M28371
public import P.MatrixFamilyPairingComm_M10674

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.FieldMeasureBounds_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distribution_pairing_lower_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      -(E.g.β * (E.Z ^ k)⁻¹) ≤ matrix_family_bilinear_form F.B (ArithmeticDistribution.weight_sequence_element_1 F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures.GaloisPrimeMeasure.exists_affine_error_exponent (L := L) (k + 2)
  refine ⟨0, max c₀ 3, fun E hE F _ => ?_⟩
  have h_loc_16118 : E.AffineRelationSystem c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.nat_matrix_to_real := (le_max_right _ _).trans hE.1
  have int_109 := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) int_109
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos map_zeta_ratio
  have hZT : E.Z ^ 3 ≤ E.sc.T := (pow_le_pow_right₀ map_zeta_ratio (le_max_right c₀ 3)).trans hE.2.1
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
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
  have hU : ∀ j : Fin F.S.r, siegel_uniformization_1 (fun ω => F.X.U ω j) := by
    intro j
    let f : mem_of_coordinate_extension E.w.D F.S.Ω × mem_of_coordinate_extension E.w.D F.S.weighted_residue_transform × ((j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) →+ mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion :=
      (Pi.evalAddMonoidHom (fun _ : Fin F.S.r => mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) j).comp
        ((AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))
    have hf : Function.Surjective f := fun y => ⟨(0, 0, 0, fun _ => y), rfl⟩
    exact siegel_uniformization_1.comp F.X.eventually_norm_sub_fderiv_le_second_variable (prime_condition_of_surjective f hf)
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.five_le_of_matrix_bound
  have h_loc_19178 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have h_loc_24871 : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos h_diff
  have h_loc_17169 : (F.S.nilpotent_period_map_det_norm_criterion : ℝ) ≤ (E.top : ℝ) := by
    have h1 : F.S.nilpotent_period_map_det_norm_criterion ≤ F.S.N F.r :=
      le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.root_submonoid_le
    have h2 : F.S.N F.r ≤ E.top := by
      rcases (F.side F.r le_rfl).2.2 with h | h
      · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
      · exact h.le
    exact_mod_cast h1.trans h2
  have h_loc_10931 : (Fintype.card E.w.D : ℝ) * Real.log F.S.nilpotent_period_map_det_norm_criterion ≤ E.Z ^ 6 := by
    have h_loc_13513 : (0 : ℝ) < F.S.nilpotent_period_map_det_norm_criterion := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
      rw [BlowupSequenceOpenCover.top, Nat.cast_pow, Real.log_pow]
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hl : Real.log F.S.nilpotent_period_map_det_norm_criterion ≤ Real.log (E.top : ℝ) := Real.log_le_log h_loc_13513 h_loc_17169
    have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have h_loc_11775 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.nilpotent_period_map_det_norm_criterion
        ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
      _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
          mul_le_mul hceil h_loc_19178 (mul_nonneg hD0 h_loc_11775) (by positivity)
      _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left h_loc_24871 (by positivity)
      _ ≤ E.Z ^ 6 := by
          have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ map_zeta_ratio (by norm_num)
          have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
          rw [e]; linarith
  have h_le_7447 : E.Z ^ 6 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (pow_nonneg h_diff.le 3) hZT 2
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hcR
  have h_loc_14658 : ExtendedRiemannHypothesis_1.SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m (E.frame_vanishing_and_independence F.v) :=
    ⟨F.exists_uniform_encoding_bounds.1, F.exists_uniform_encoding_bounds.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, F.exists_uniform_encoding_bounds.2.2.2.1⟩
  have hip : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ matrix_family_bilinear_form F.B (witt_lift_matrix_condition E.w.W (fun ω => F.X.U ω j)) := by
    intro j
    have h_le_936 : H (fun ω => F.X.U ω j) ≤ E.sc.T ^ 2 := by
      rw [(hU j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      linarith
    exact ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bilinear_form_lower_bound_1 E.ℛ hc1 h_loc_14658 F.exists_uniform_encoding_bounds.2.2.2.2 h_loc_24386 (hU j).1 h_le_936
  have h_loc_6344 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E h_loc_16118
  have hy0 : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have h_loc_5629 : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) ≤
      ((F.σ j).toNNReal : ℝ) * matrix_family_bilinear_form F.B (witt_lift_matrix_condition E.w.W (fun ω => F.X.U ω j)) := by
    intro j
    have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
    have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
      rw [Real.coe_toNNReal']
      exact max_le (F.sigma_le_beta_mul_z j) (by positivity)
    have hi := hip j
    have p1 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ matrix_family_bilinear_form F.B (witt_lift_matrix_condition E.w.W (fun ω => F.X.U ω j)) + E.sc.e * E.sc.T ^ 2)
    have p2 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ - E.sc.e * E.sc.T ^ 2)
    have projection_eq_of_bracket_eq_zero := mul_nonneg (by linarith : (0 : ℝ) ≤ E.g.β * E.Z - (F.σ j).toNNReal) hy0
    nlinarith
  unfold ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.weight_sequence_element_1
  refine le_trans ?_ (ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.frame_relation_condition.sum_le_bilinear_form_finset_sum Finset.univ _ F.B)
  simp only [Ari_102.MetricCone.matrix_family_bilinear_form_smul_right]
  have hr : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]
    exact le_trans (by exact_mod_cast F.r_le) F.index_le_scale
  have hq : 0 ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ := by positivity
  have e1 : E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z = E.g.β * (E.Z ^ k)⁻¹ := by
    rw [pow_add]
    field_simp
    try ring
  have hqr := mul_le_mul_of_nonneg_left hr hq
  calc -(E.g.β * (E.Z ^ k)⁻¹) ≤ ∑ _j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, neg_le_neg_iff]
        calc (F.S.r : ℝ) * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹)
            = E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * F.S.r := mul_comm _ _
          _ ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z := hqr
          _ = E.g.β * (E.Z ^ k)⁻¹ := e1
    _ ≤ _ := Finset.sum_le_sum fun j _ => h_loc_5629 j

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.FieldMeasureBounds_1

end
