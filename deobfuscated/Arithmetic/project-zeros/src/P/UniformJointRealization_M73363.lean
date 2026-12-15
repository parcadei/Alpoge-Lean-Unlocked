module

public import P.IntegralMatrixRealization_M20465
public import P.IndependentPairApproximation_M55734
public import P.PadicCoefficientPi_M81318
public import P.WeightSequenceBounds_M17198
public import P.PrimePowerLiftConditionReindex_M74183
public import P.EntropyLeOfObservable_M67268
public import P.TendstoOfFlatValuationTransfer_M30314

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.AdelicIntegration_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section invariant_pair_family

variable {E : BlowupSequenceOpenCover L}

theorem coordinate_eq_integral_add_residue (F : E.WeightSequenceData) (j : Fin F.S.r) (ω : characteristic_locus) :
    F.X.X' j ω = IntegralMatrixRealization F j ω + Local_1.ResidueConfigurations_1.change_residue_modulus (F.S.N j) (F.X.U ω j) := by
  unfold IntegralMatrixRealization
  exact (sub_add_cancel _ _).symm

theorem uniform_shifted_coordinates (F : E.WeightSequenceData) : siegel_uniformization_1 fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  siegel_uniformization_1.exists_level_three_translate (F.X.uniformization_of_basis_images F.S.r le_rfl)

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

theorem modulus_add_le (F : E.WeightSequenceData) (j : ℕ) : ∀ k : ℕ, j + k ≤ F.S.r → F.S.N (j + k) ≤ F.S.N j := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := F.S.level_eq_mul_next (j + k) (by omega)
    have eva_108 : F.S.N (j + k) ≠ 0 := NeZero.ne _
    have hP : 0 < F.S.P * F.S.P ^ F.S.υ := by
      rcases Nat.eq_zero_or_pos (F.S.P * F.S.P ^ F.S.υ) with h | h
      · rw [h2, h, zero_mul] at eva_108
        exact absurd rfl eva_108
      · exact h
    have h3 : F.S.N (j + k + 1) ≤ F.S.N (j + k) := by
      rw [h2]
      exact Nat.le_mul_of_pos_left _ hP
    rw [← add_assoc]
    exact le_trans h3 h1

end invariant_pair_family

theorem sequence_different_bound : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ (F : E.WeightSequenceData) (j : Fin F.S.r),
    dist (E.ℛ.pow_100 (F.e j) (F.S.N j) (F.X.X' j) ⊞₂ (F.σ j / E.A).toNNReal • witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F j))
      (E.ℛ.pow_100 (F.e j) F.S.nilpotent_period_map_det_norm_criterion (fun ω => F.X.U ω j) ⊞₂ (F.σ j / E.A).toNNReal • witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F j)) ≤
      3 * (E.sc.e * E.sc.T ^ 2) := by
  obtain ⟨c₁, h₁⟩ := joint_residue_probability_bound (L := L)
  refine ⟨c₁ + 10, ?_⟩
  intro E hE F j
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (by omega)
  obtain ⟨hcR, -, -⟩ := hE
  have hr := F.r_eq
  have hj := j.isLt
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.number_field_measure_eq
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [BlowupSequenceOpenCover.A, Real.coe_toNNReal _ (mul_nonneg h_ne_zero_1056.le h_diff.le)]
  have h_ne_zero_861 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hcR
  have hm1 : 1 ≤ F.m' := F.one_le_m.trans F.nat_abs_le_level_bound
  have h_loc_14658 : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e j) :=
    ⟨hm1, F.index_le_scale_size, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, PlaceFamily.FinitePlaceMeasure.weight_sequence_power_series_condition F j⟩
  have h_loc_5708 : SmallRangeSequence E.w E.sc F.m' (F.S.N j) := F.adm j (by omega)
  have h_loc_24473 : siegel_uniformization_1 fun ω => (IntegralMatrixRealization F j ω, F.X.U ω j) :=
    (joint_iff_marginals_and_independence.1 (uniform_joint_realization F)).1 j
  have h_le_1128 : siegel_uniformization_1 (IntegralMatrixRealization F j) := siegel_uniformization_1.exists_level_three_translate h_loc_24473
  have hXZ : siegel_uniformization_1 (exi_114 (fun ω => F.X.U ω j) (IntegralMatrixRealization F j)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_24473 (Equiv.prodComm _ _)
  have hX' : siegel_uniformization_1 (F.X.X' j) := (joint_iff_marginals_and_independence.1 (uniform_shifted_coordinates F)).1 j
  have hH : H (IntegralMatrixRealization F j) ≤ E.sc.T ^ 2 := by
    rw [siegel_uniformization_1.H h_le_1128]
    have hcard : Real.log (Fintype.card (mem_of_coordinate_extension E.w.D (F.S.N j))) =
        (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j) := by
      have : (Fintype.card (mem_of_coordinate_extension E.w.D (F.S.N j)) : ℝ) = ((F.S.N j : ℕ) : ℝ) ^ Fintype.card E.w.D := by
        simp [mem_of_coordinate_extension, Fintype.card_pi, ZMod.card]
      rw [this, Real.log_pow]
    rw [hcard]
    exact h_loc_5708.2.trans (le_self_pow₀ pol_110 (by norm_num))
  have is_unit_of_invertible_change : ∀ τ k μ, F.e j τ k μ ≤ (F.σ j / E.A).toNNReal := by
    intro τ k μ
    simp only [WeightSequenceData.e, galois_weight_of_sequence]
    split_ifs
    · have hind : (E.real_slice F.i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
        unfold Set.indicator
        split_ifs <;> simp
      calc (F.α (k + j) / (E.A : ℝ)).toNNReal * (E.real_slice F.i).indicator 1 μ
          ≤ (F.α (k + j) / (E.A : ℝ)).toNNReal * 1 := mul_le_mul_of_nonneg_left hind (by positivity)
        _ = (F.α (k + j) / (E.A : ℝ)).toNNReal := mul_one _
        _ ≤ (F.σ j / E.A).toNNReal := Real.toNNReal_le_toNNReal
            (div_le_div_of_nonneg_right ((F.alpha_le_one _).trans (F.scale_witness (Nat.le_add_left _ _))) h_ne_zero_861.le)
    · positivity
  have hs : (F.σ j / E.A).toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one, div_le_one h_ne_zero_861, hA]
    exact F.sigma_le_beta_mul_z j
  have h_loc_17169 : F.S.nilpotent_period_map_det_norm_criterion * E.Υ ≤ F.S.N j := by
    have h1 := modulus_add_le F j (F.S.r - j) (by omega)
    rw [show (j : ℕ) + (F.S.r - j) = F.S.r by omega] at h1
    have h2 := F.root_submonoid_le
    rw [← hr] at h2
    rw [mul_comm]
    exact le_trans h2 h1
  have hw := (h₁ E h_loc_9427 0 (F.S.N j) F.S.nilpotent_period_map_det_norm_criterion (IntegralMatrixRealization F j) (fun ω => F.X.U ω j) h_loc_24473 h_loc_17169).1
  have hc : E.add_residue_representatives (IntegralMatrixRealization F j) (fun ω => F.X.U ω j) = F.X.X' j := by
    funext ω
    rw [coordinate_eq_integral_add_residue F j ω]
    rfl
  rw [hc] at hw
  have exi_115 : (fun o => E.w.conjugate_integer_family 1 (F.X.X' j) o ≠
        1 * E.w.conjugate_integer_family 1 (fun ω => F.X.U ω j) o + exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (IntegralMatrixRealization F j o)) =
      (fun o => E.w.conjugate_integer_family 1 (F.X.X' j) o ≠ E.w.conjugate_integer_family 1 (IntegralMatrixRealization F j) o + E.w.conjugate_integer_family 1 (fun ω => F.X.U ω j) o) := by
    funext o
    rw [one_mul, add_comm]
  have hpr : thi_100 (fun o => E.w.conjugate_integer_family 1 (F.X.X' j) o ≠
      1 * E.w.conjugate_integer_family 1 (fun ω => F.X.U ω j) o + exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1) (IntegralMatrixRealization F j o)) ≤ E.sc.τ / 8 := by
    rw [exi_115]
    linarith [E.sc.tau_pos]
  exact ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.galois_coordinate_transfer E.ℛ hc1 h_loc_14658 F.small_range_sequence h_loc_5708 hXZ hX' hH is_unit_of_invertible_change hs 1 (Or.inl rfl)
    (exists_uniform_adjoint_residual_bound (E.w.is_transcendence_basis_sum_elim 1)) hpr

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.AdelicIntegration_1

end
