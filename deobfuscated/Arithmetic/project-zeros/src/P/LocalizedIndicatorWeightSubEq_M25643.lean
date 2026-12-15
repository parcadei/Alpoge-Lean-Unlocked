module

public import P.MulVecEqDerivativeSum_M49084
public import P.IntegralMatrixRealization_M20465
public import P.WeightedSumOnCountFibre_M75290
public import P.BilinearFormLowerBound_M42036
public import P.ExistsAffineErrorExponent_M28371
public import P.WeightSequenceBounds_M17198
public import P.MatrixFamilyPairingComm_M10674
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.ArithmeticMeasure_7
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem siegel_uniformization_minor {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) : siegel_uniformization_1 fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  siegel_uniformization_1.exists_level_three_translate (F.X.uniformization_of_basis_images F.S.r le_rfl)

theorem uniform_realization_pair {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) :
    siegel_uniformization_1 fun ω (j : Fin F.S.r) => (IntegralMatrixRealization F j ω, F.X.U ω j) := by
  have h := F.X.uniformization_of_basis_images F.S.r le_rfl
  let e : ((i : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → mem_of_coordinate_extension E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) ≃
      ((j : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N j) × mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → mem_of_coordinate_extension E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - Local_1.ResidueConfigurations_1.change_residue_modulus (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + Local_1.ResidueConfigurations_1.change_residue_modulus (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : siegel_uniformization_1 (exi_114 (fun ω (j : Fin F.S.r) => (IntegralMatrixRealization F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h e
  exact siegel_uniformization_1.exists_level_three_translate h2

theorem localized_indicator_weight_sub_eq (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.WeightSequenceData,
    -(E.Z ^ k)⁻¹ ≤ matrix_family_bilinear_form (u₀ F) (coordinate_image F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures.GaloisPrimeMeasure.exists_affine_error_exponent (L := L) (k + 2)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have h_loc_16118 : E.AffineRelationSystem c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.nat_matrix_to_real := (le_max_right _ _).trans hE.1
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by norm_num) hcR
  have hr := F.r_eq
  have int_109 := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) int_109
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos map_zeta_ratio
  have pol_110 : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.hundred_le_thirtieth_power]
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [BlowupSequenceOpenCover.A, Real.coe_toNNReal _ (mul_nonneg h_ne_zero_1056.le h_diff.le)]
  have h_ne_zero_861 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hm1 : 1 ≤ F.m' := F.one_le_m.trans F.nat_abs_le_level_bound
  have h_loc_14658 : ∀ j, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.index_le_scale_size, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, PlaceFamily.FinitePlaceMeasure.weight_sequence_power_series_condition F j⟩
  have h_loc_5708 : ∀ i : Fin F.S.r, SmallRangeSequence E.w E.sc F.m' (F.S.N i) := fun i => F.adm i (by have := i.isLt; omega)
  have hUX' : ∀ i : Fin F.S.r, siegel_uniformization_1 (F.X.X' i) := fun i => (joint_iff_marginals_and_independence.1 (siegel_uniformization_minor F)).1 i
  have h_le_1128 : ∀ j : Fin F.S.r, siegel_uniformization_1 (IntegralMatrixRealization F j) := fun j => siegel_uniformization_1.exists_level_three_translate ((joint_iff_marginals_and_independence.1 (uniform_realization_pair F)).1 j)
  have h_mem_1333 : ∀ j : Fin F.S.r, H (IntegralMatrixRealization F j) ≤ E.sc.T ^ 2 := by
    intro j
    rw [(h_le_1128 j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h1 := (h_loc_5708 j).2
    have h2 : E.sc.T ≤ E.sc.T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
    linarith
  have he0 : 0 < E.sc.e := E.sc.ramification_index_pos
  have tan_101 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by positivity
  have h_loc_7251 : ∀ i j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤
      matrix_family_bilinear_form (E.ℛ.pow_100 (F.e i) (F.S.N i) (F.X.X' i)) (witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F j)) := fun i j =>
    ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bilinear_form_lower_bound_1 E.ℛ hc1 (h_loc_14658 i) (h_loc_5708 i) (hUX' i) (h_le_1128 j).1 (h_mem_1333 j)
  have height_bihomogeneous_le : ∀ j : Fin F.S.r, -((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ matrix_family_bilinear_form (u₀ F) (witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F j)) := by
    intro j
    unfold u₀ BlowupSequenceOpenCover.residue_family_element
    rw [Ari_102.MetricCone.matrix_family_pairing_comm]
    refine le_trans ?_ (ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.frame_relation_condition.sum_le_bilinear_form_finset_sum Finset.univ _ _)
    calc -((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)) = ∑ _i : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => by rw [Ari_102.MetricCone.matrix_family_pairing_comm]; exact h_loc_7251 i j
  have tangent_size_one_of_height_axioms : 0 ≤ (F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2) := by positivity
  have h_loc_6126 : -((F.S.r : ℝ) * (E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)))) ≤
      matrix_family_bilinear_form (u₀ F) (weight_sequence_function F) := by
    unfold weight_sequence_function
    refine le_trans ?_ (ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.frame_relation_condition.sum_le_bilinear_form_finset_sum Finset.univ _ _)
    simp only [Ari_102.MetricCone.matrix_family_bilinear_form_smul_right]
    have h_loc_5629 : ∀ j : Fin F.S.r, -(E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2))) ≤
        ((F.σ j).toNNReal : ℝ) * matrix_family_bilinear_form (u₀ F) (witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F j)) := by
      intro j
      have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
      have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
        rw [Real.coe_toNNReal']
        exact max_le (F.sigma_le_beta_mul_z j) (by positivity)
      have p1 := mul_le_mul_of_nonneg_left (height_bihomogeneous_le j) hs0
      have p2 := mul_le_mul_of_nonneg_right hs1 tangent_size_one_of_height_axioms
      linarith
    calc _ = ∑ _j : Fin F.S.r, -(E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => h_loc_5629 j
  have h_linIndep_34 : (F.S.r : ℝ) ≤ E.Z := by
    rw [hr]; exact le_trans (by exact_mod_cast F.r_le) F.index_le_scale
  have h_loc_6344 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E h_loc_16118
  unfold coordinate_image
  rw [Ari_102.MetricCone.matrix_family_bilinear_form_smul_right, NNReal.coe_inv]
  have h1 := mul_le_mul_of_nonneg_left h_loc_6126 (inv_nonneg.mpr h_ne_zero_861.le)
  have eva_108 : E.g.β * E.Z ≠ 0 := by positivity
  have e1 : (E.A : ℝ)⁻¹ * -((F.S.r : ℝ) * (E.g.β * E.Z * ((F.S.r : ℝ) * (E.sc.e * E.sc.T ^ 2)))) =
      -((F.S.r : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2)) := by
    rw [hA]; field_simp
  have rea_104 : (F.S.r : ℝ) ^ 2 ≤ E.Z ^ 2 := pow_le_pow_left₀ (by positivity) h_linIndep_34 2
  have h2 : (F.S.r : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ :=
    mul_le_mul rea_104 h_loc_6344 tan_101 (by positivity)
  have e2 : E.Z ^ 2 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ := by
    rw [pow_add]; field_simp
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.ArithmeticMeasure_7

end
