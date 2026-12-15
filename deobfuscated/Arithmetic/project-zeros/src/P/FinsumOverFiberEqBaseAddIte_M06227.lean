module

public import P.MulVecEqDerivativeSum_M49084
public import P.WeightedSumOnCountFibre_M75290
public import P.BilinearFormLowerBound_M42036
public import P.ExistsAffineErrorExponent_M28371
public import P.MatrixFamilyPairingComm_M10674
public import P.PrimePowerLiftConditionReindex_M74183
public import P.EntropyLeOfObservable_M67268

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.ArithmeticHadamardSpace
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : BlowupSequenceOpenCover L}

theorem uniform_joint_realization (F : E.WeightSequenceData) : siegel_uniformization_1 fun ω (j : Fin F.S.r) => (IntegralMatrixRealization F j ω, F.X.U ω j) := by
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

theorem integral_matrix_uniformization_and_height (F : E.WeightSequenceData) (j : Fin F.S.r) : siegel_uniformization_1 (IntegralMatrixRealization F j) ∧ H (IntegralMatrixRealization F j) ≤ E.sc.T ^ 2 := by
  have h_le_1128 : siegel_uniformization_1 (IntegralMatrixRealization F j) := by
    let g : ((i : Fin F.S.r) → mem_of_coordinate_extension E.w.D (F.S.N i) × mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) →+ mem_of_coordinate_extension E.w.D (F.S.N j) :=
      (AddMonoidHom.fst _ _).comp
        (Pi.evalAddMonoidHom (fun i : Fin F.S.r => mem_of_coordinate_extension E.w.D (F.S.N i) × mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) j)
    have hg : Function.Surjective g := fun y =>
      ⟨Pi.single (M := fun i : Fin F.S.r => mem_of_coordinate_extension E.w.D (F.S.N i) × mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) j (y, 0), by
        show (Pi.single (M := fun i : Fin F.S.r => mem_of_coordinate_extension E.w.D (F.S.N i) × mem_of_coordinate_extension E.w.D F.S.nilpotent_period_map_det_norm_criterion) j (y, 0) j).1 = y
        rw [Pi.single_eq_same]⟩
    exact siegel_uniformization_1.comp (uniform_joint_realization F) (prime_condition_of_surjective g hg)
  refine ⟨h_le_1128, ?_⟩
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_loc_5708 : SmallRangeSequence E.w E.sc F.m' (F.S.N j) := F.adm j (by have h1 := j.isLt; have h2 := F.r_eq; omega)
  rw [siegel_uniformization_1.H h_le_1128]
  have hcard : Real.log (Fintype.card (mem_of_coordinate_extension E.w.D (F.S.N j))) =
      (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j) := by
    have : (Fintype.card (mem_of_coordinate_extension E.w.D (F.S.N j)) : ℝ) = ((F.S.N j : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      simp [mem_of_coordinate_extension, Fintype.card_pi, ZMod.card]
    rw [this, Real.log_pow]
  rw [hcard]
  exact h_loc_5708.2.trans (le_self_pow₀ pol_110 (by norm_num))

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.ArithmeticHadamardSpace

namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.ArithmeticMeasure_7
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finsum_over_fiber_eq_base_add_ite (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.WeightSequenceData,
    -(E.g.β * (E.Z ^ k)⁻¹) ≤ (E.A : ℝ) * matrix_family_bilinear_form F.B (coordinate_image F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.LocalMeasures.GaloisPrimeMeasure.exists_affine_error_exponent (L := L) (k + 2)
  refine ⟨max c₀ 3, fun E hE F => ?_⟩
  have h_loc_16118 : E.AffineRelationSystem c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.nat_matrix_to_real := (le_max_right _ _).trans hE.1
  have int_109 := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) int_109
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos map_zeta_ratio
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
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hcR
  have h_loc_14658 : ExtendedRiemannHypothesis_1.SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m (E.frame_vanishing_and_independence F.v) :=
    ⟨F.exists_uniform_encoding_bounds.1, F.exists_uniform_encoding_bounds.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, F.exists_uniform_encoding_bounds.2.2.2.1⟩
  have hip : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ matrix_family_bilinear_form F.B (witt_lift_matrix_condition E.w.W (ArithmeticDistribution.IntegralMatrixRealization F j)) := fun j =>
    ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bilinear_form_lower_bound_1 E.ℛ hc1 h_loc_14658 F.exists_uniform_encoding_bounds.2.2.2.2 h_loc_24386 (ArithmeticHadamardSpace.integral_matrix_uniformization_and_height F j).1.1
      (ArithmeticHadamardSpace.integral_matrix_uniformization_and_height F j).2
  have h_loc_6344 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E h_loc_16118
  have hy0 : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have h_loc_5629 : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) ≤
      ((F.σ j).toNNReal : ℝ) * matrix_family_bilinear_form F.B (witt_lift_matrix_condition E.w.W (ArithmeticDistribution.IntegralMatrixRealization F j)) := by
    intro j
    have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
    have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
      rw [Real.coe_toNNReal']
      exact max_le (F.sigma_le_beta_mul_z j) (by positivity)
    have hi := hip j
    have p1 := mul_nonneg hs0
      (by linarith : (0 : ℝ) ≤ matrix_family_bilinear_form F.B (witt_lift_matrix_condition E.w.W (ArithmeticDistribution.IntegralMatrixRealization F j)) + E.sc.e * E.sc.T ^ 2)
    have p2 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ - E.sc.e * E.sc.T ^ 2)
    have projection_eq_of_bracket_eq_zero := mul_nonneg (by linarith : (0 : ℝ) ≤ E.g.β * E.Z - (F.σ j).toNNReal) hy0
    nlinarith
  have hsum : -(E.g.β * (E.Z ^ k)⁻¹) ≤ matrix_family_bilinear_form F.B (ArithmeticDistribution.weight_sequence_function F) := by
    unfold ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.weight_sequence_function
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
  have h_ne_zero_861 : (E.A : ℝ) ≠ 0 := by exact_mod_cast witt_coefficient_ne_zero E
  rw [coordinate_image]
  simp only [Ari_102.MetricCone.matrix_family_bilinear_form_smul_right, NNReal.coe_inv]
  rw [← mul_assoc, mul_inv_cancel₀ h_ne_zero_861, one_mul]
  exact hsum

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.ArithmeticMeasure_7

end
