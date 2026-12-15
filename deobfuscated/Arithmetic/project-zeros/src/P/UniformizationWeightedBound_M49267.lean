module

public import P.IntegralMatrixRealization_M20465
public import P.UniformJointRealization_M73363
public import P.UniformLinearCombinationBound_M73301
public import P.UniformizationOfEncodingBounds_M69489
public import P.BilinearFormLowerBound_M42036
public import P.WeightSequenceBounds_M17198
public import P.CardSqLeScale_M17171
public import P.ExistsUniformValuationBoundOfIsAlgebra_M38995
public import P.MatrixFamilyPairingComm_M10674
public import P.DistNormalizeLeOfZero_M88122
public import P.PrimePowerLiftConditionReindex_M74183
public import P.TendstoOfFlatValuationTransfer_M30314
public import P.DistSqEqSymmIntegral_M12889
public import P.FinsetSumMemCone_M52545
public import P.PolarConeSmulAdd_M19620

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AdelicIntegration_1

variable {E : BlowupSequenceOpenCover L}

theorem bounded_parameter_of_observable_relation {Γ Δ : Type} {Y : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (h : observable_relation Y Z) {y : E.w.W.M.F} (hy : bou_100 Y y) :
    bou_100 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem le_of_sq_le_of_one_le {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ y) (hy : 1 ≤ y) : x ≤ y := by
  by_contra hc
  push_neg at hc
  have h1 : 1 < x := lt_of_le_of_lt hy hc
  nlinarith

theorem uniformization_weighted_bound (x y : E.w.W.M.F) : isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  have h := dist_translate_scaled_sum x y (0 : E.w.W.M.F) 0
  have h0 : (0 : E.w.W.M.F) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem valuation_le_fixed_point_bound (E : BlowupSequenceOpenCover L) (y x x' : E.w.W.M.F) :
    E.S.b y (E.S.exists_fixed_tripotent_of_idempotent x) - 2 * isi_100 y * dist x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation ≤ E.S.b y (E.S.exists_fixed_tripotent_of_idempotent x') := by
  have h0 : E.S.exists_alg_closed_valuation_extension.compact_chart_density_gluing (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent x) = 0 := (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties x x).2.1
  have h_loc_23187 : E.S.exists_alg_closed_valuation_extension.compact_chart_density_gluing (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent x') = 0 := (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties x' x').2.1
  have hd : dist (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent x) (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent x') ≤ dist x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation := (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties x x').1
  have hl := E.S.exists_alg_closed_valuation_extension.lipschitz_difference_bound y h0 h_loc_23187
  have hy : 0 ≤ isi_100 y := dist_nonneg
  have : 2 * isi_100 y * dist (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent x) (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent x') ≤ 2 * isi_100 y * dist x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  have := (abs_le.mp hl).2
  show E.S.exists_alg_closed_valuation_extension.b y (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent x) - _ ≤ E.S.exists_alg_closed_valuation_extension.b y (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent x')
  linarith

theorem coordinate_eq_of_data_eq (F : E.WeightSequenceData) (j : Fin F.S.r) (ω : characteristic_locus) :
    F.X.X' j ω = IntegralMatrixRealization F j ω + Local_1.ResidueConfigurations_1.change_residue_modulus (F.S.N j) (F.X.U ω j) := by
  unfold IntegralMatrixRealization
  exact (sub_add_cancel _ _).symm

theorem uniform_initial_coordinate (F : E.WeightSequenceData) : siegel_uniformization_1 (F.X.X 0) := by
  have h := F.X.uniformization_of_basis_images 0 (Nat.zero_le _)
  have h1 := siegel_uniformization_1.exists_level_three_translate (siegel_uniformization_1.snd h)
  exact (joint_iff_marginals_and_independence.1 h1).1 ⟨0, by omega⟩

theorem siegel_uniformization_sequence (F : E.WeightSequenceData) : siegel_uniformization_1 fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  siegel_uniformization_1.exists_level_three_translate (F.X.uniformization_of_basis_images F.S.r le_rfl)

theorem gluing_trace_uniformization (F : E.WeightSequenceData) : siegel_uniformization_1 fun ω (j : Fin F.S.r) => (IntegralMatrixRealization F j ω, F.X.U ω j) := by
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

theorem constant_radius_family_estimate : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.WeightSequenceData,
    dist (F.u ⊞₂ weight_sequence_function F) (weight_sequence_element_2 F ⊞₂ weight_sequence_function F) ^ 2 ≤
      (E.A : ℝ) ^ 2 * (8 * F.S.r * (10 * E.sc.T ^ 2) * (3 * (E.sc.e * E.sc.T ^ 2))) := by
  classical
  obtain ⟨c₁, h₁⟩ := sequence_different_bound (L := L)
  refine ⟨c₁ + 10, ?_⟩
  intro E hE F
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (by omega)
  obtain ⟨hcR, hZc, -⟩ := hE
  have hr := F.r_eq
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have h_loc_22210 : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ E.sc.T := by linarith
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ map_zeta_ratio (by omega : c₁ + 10 ≠ 0)).trans hZc
  have h_loc_24193 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (PlaceFamily.FinitePlaceMeasure.card_sq_le_scale E).trans hZT
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [BlowupSequenceOpenCover.A, Real.coe_toNNReal _ (mul_nonneg h_ne_zero_1056.le h_diff.le)]
  have h_ne_zero_861 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hcR
  have nor_101 : 2 ≤ E.nat_matrix_to_real := le_trans (by omega) hcR
  have hm1 : 1 ≤ F.m' := F.one_le_m.trans F.nat_abs_le_level_bound
  have h_loc_14658 : ∀ j, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.index_le_scale_size, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, PlaceFamily.FinitePlaceMeasure.weight_sequence_power_series_condition F j⟩
  have h_loc_5708 : ∀ i : Fin F.S.r, SmallRangeSequence E.w E.sc F.m' (F.S.N i) := fun i => F.adm i (by have := i.isLt; omega)
  have h_le_6533 : ∀ i : Fin F.S.r, 0 ≤ F.σ i := by
    intro i
    have h1 := F.scale_witness (show (i : ℕ) ≤ F.r by have := i.isLt; omega)
    rw [F.finite_matrix_identity_3 F.r le_rfl] at h1
    exact h1
  have h_le_5373 : siegel_uniformization_1 fun ω (j : Fin F.S.r) => (IntegralMatrixRealization F j ω, F.X.U ω j) := gluing_trace_uniformization F
  have h_loc_24473 : ∀ i : Fin F.S.r, siegel_uniformization_1 fun ω => (IntegralMatrixRealization F i ω, F.X.U ω i) := fun i =>
    (joint_iff_marginals_and_independence.1 h_le_5373).1 i
  have h_le_1128 : ∀ i : Fin F.S.r, siegel_uniformization_1 (IntegralMatrixRealization F i) := fun i => siegel_uniformization_1.exists_level_three_translate (h_loc_24473 i)
  have h_loc_12483 : ∀ i : Fin F.S.r, siegel_uniformization_1 fun ω => F.X.U ω i := fun i => siegel_uniformization_1.snd (h_loc_24473 i)
  have hUX' : ∀ i : Fin F.S.r, siegel_uniformization_1 (F.X.X' i) := fun i =>
    (joint_iff_marginals_and_independence.1 (siegel_uniformization_sequence F)).1 i
  have h_loc_20650 : ∀ i : Fin F.S.r, observable_relation (F.X.X' i) fun ω => (IntegralMatrixRealization F i ω, F.X.U ω i) := by
    intro i ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    rw [coordinate_eq_of_data_eq F i ω, coordinate_eq_of_data_eq F i ω', h1, h2]
  set a : Fin F.S.r → E.w.W.M.F := fun i => E.ℛ.pow_100 (F.e i) (F.S.N i) (F.X.X' i) with ha
  set a' : Fin F.S.r → E.w.W.M.F := fun i => E.ℛ.pow_100 (F.e i) F.S.nilpotent_period_map_det_norm_criterion (fun ω => F.X.U ω i) with ha'
  set s : Fin F.S.r → ℝ≥0 := fun i => (F.σ i / E.A).toNNReal with hs
  set b : Fin F.S.r → E.w.W.M.F := fun i => s i • witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F i) with hb
  set c : Fin F.S.r → E.w.W.M.F := fun i => a' i ⊞₂ b i with hc
  have haN : ∀ i, mem_polar_cone_1 (a i) := fun i => E.ℛ.preserved_under_nonneg_shift (F.X.X' i) (h_loc_14658 i) (h_loc_5708 i) (hUX' i)
  have h_loc_3328 : ∀ i, mem_polar_cone_1 (a' i) := fun i => E.ℛ.preserved_under_nonneg_shift _ (h_loc_14658 i) F.small_range_sequence (h_loc_12483 i)
  have h_le_3292 : ∀ i, mem_polar_cone_1 (b i) := fun i => (mem_polar_cone_of_local (h_le_1128 i).1 : mem_polar_cone_1 (witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F i))).smul _
  have hle_103 : ∀ i, mem_polar_cone_1 (c i) := fun i => (E.w.toExt.polar_cone_smul_add).2.1 _ _ (h_loc_3328 i) (h_le_3292 i)
  have haF : ∀ i, bou_100 (fun ω => (IntegralMatrixRealization F i ω, F.X.U ω i)) (a i) := fun i =>
    bounded_parameter_of_observable_relation (h_loc_20650 i) (E.ℛ.fix (F.X.X' i) (h_loc_14658 i) (h_loc_5708 i) (hUX' i))
  have h_mem_232 : ∀ i, bou_100 (fun ω => (IntegralMatrixRealization F i ω, F.X.U ω i)) (a' i) := fun i =>
    bounded_parameter_of_observable_relation (fun ω ω' h => congrArg Prod.snd h) (E.ℛ.fix _ (h_loc_14658 i) F.small_range_sequence (h_loc_12483 i))
  have hbF : ∀ i, bou_100 (fun ω => (IntegralMatrixRealization F i ω, F.X.U ω i)) (b i) := fun i =>
    (box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ (bounded_parameter_of_observable_relation (fun ω ω' h => congrArg Prod.fst h) (bounded_parameter_set_of_loc (h_le_1128 i).1))
  have hcF : ∀ i, bou_100 (fun ω => (IntegralMatrixRealization F i ω, F.X.U ω i)) (c i) := fun i =>
    (box_cone_and_is_closed_of_bounded_parameters _).1.box _ (h_mem_232 i) _ (hbF i)
  have h_loc_10516 : (1 : ℝ) ≤ 2 * E.sc.T ^ 2 := by nlinarith
  have hrd : ∀ i (q : ℕ) [NeZero q] (X : characteristic_locus → mem_of_coordinate_extension E.w.D q), SmallRangeSequence E.w E.sc F.m' q → siegel_uniformization_1 X →
      isi_100 (E.ℛ.pow_100 (F.e i) q X) ≤ 2 * E.sc.T ^ 2 := by
    intro i q _ X hq hX
    have h := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.power_basis_different_norm_bound E.ℛ hc1 nor_101 (h_loc_14658 i) hq hX
    refine le_of_sq_le_of_one_le dist_nonneg (h.trans ?_) h_loc_10516
    nlinarith
  have hna : ∀ i, isi_100 (a i) ≤ 10 * E.sc.T ^ 2 := fun i => (hrd i _ _ (h_loc_5708 i) (hUX' i)).trans (by nlinarith)
  have h_loc_20905 : ∀ i, isi_100 (a' i) ≤ 2 * E.sc.T ^ 2 := fun i => hrd i _ _ F.small_range_sequence (h_loc_12483 i)
  have hnb : ∀ i, isi_100 (b i) ≤ E.sc.T := by
    intro i
    have hq := (h_loc_5708 i).2
    have hF := BlowupSequenceOpenCover.size_sq_eq_log_card E (IntegralMatrixRealization F i) (h_le_1128 i)
    have hcard : Real.log (Fintype.card (mem_of_coordinate_extension E.w.D (F.S.N i))) =
        (Fintype.card E.w.D : ℝ) * Real.log (F.S.N i) := by
      have : (Fintype.card (mem_of_coordinate_extension E.w.D (F.S.N i)) : ℝ) = ((F.S.N i : ℕ) : ℝ) ^ Fintype.card E.w.D := by
        simp [mem_of_coordinate_extension, Fintype.card_pi, ZMod.card]
      rw [this, Real.log_pow]
    have h_loc_17884 : isi_100 (witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F i)) ≤ E.sc.T :=
      le_of_sq_le_of_one_le dist_nonneg (by rw [hF, hcard]; exact hq) pol_110
    have hs1 : (s i : ℝ) ≤ 1 := by
      simp only [hs, Real.coe_toNNReal']
      refine max_le ?_ zero_le_one
      rw [div_le_one h_ne_zero_861, hA]
      exact F.sigma_le_beta_mul_z i
    show isi_100 (s i • witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F i)) ≤ E.sc.T
    rw [MetricCone.gauss_valuation_smul]
    calc (s i : ℝ) * isi_100 (witt_lift_matrix_condition E.w.W (IntegralMatrixRealization F i)) ≤ 1 * E.sc.T :=
          mul_le_mul hs1 h_loc_17884 dist_nonneg zero_le_one
      _ = E.sc.T := one_mul _
  have hnc : ∀ i, isi_100 (c i) ≤ 10 * E.sc.T ^ 2 := by
    intro i
    have h := uniformization_weighted_bound (E := E) (a' i) (b i)
    have := h_loc_20905 i
    have := hnb i
    show isi_100 (a' i ⊞₂ b i) ≤ _
    nlinarith
  have h_lt_1298 : ∀ i, isi_100 (b i) ≤ 10 * E.sc.T ^ 2 := fun i => (hnb i).trans (by nlinarith)
  have hd : ∀ i, dist (a i ⊞₂ b i) (c i) ≤ 3 * (E.sc.e * E.sc.T ^ 2) := fun i => h₁ E h_loc_9427 F i
  have hd' : ∀ i, dist (a' i ⊞₂ b i) (c i) ≤ 0 := fun i => by simp [hc]
  have h1 := WittRootMetric.uniform_linear_combination_bound E.w (fun i ω => (IntegralMatrixRealization F i ω, F.X.U ω i)) h_le_5373 a b c
    (10 * E.sc.T ^ 2) (3 * (E.sc.e * E.sc.T ^ 2)) haN h_le_3292 hle_103 haF hbF hcF hna h_lt_1298 hnc hd
  have h2 := WittRootMetric.uniform_linear_combination_bound E.w (fun i ω => (IntegralMatrixRealization F i ω, F.X.U ω i)) h_le_5373 a' b c
    (10 * E.sc.T ^ 2) 0 h_loc_3328 h_le_3292 hle_103 h_mem_232 hbF hcF (fun i => (h_loc_20905 i).trans (by nlinarith)) h_lt_1298 hnc hd'
  rw [mul_zero] at h2
  have h_le_6587 : dist (prime_power_fiber_scaling_finset_sum Finset.univ a' ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ b) (prime_power_fiber_scaling_finset_sum Finset.univ c) = 0 := by
    have := sq_nonneg (dist (prime_power_fiber_scaling_finset_sum Finset.univ a' ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ b) (prime_power_fiber_scaling_finset_sum Finset.univ c))
    have h3 : dist (prime_power_fiber_scaling_finset_sum Finset.univ a' ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ b) (prime_power_fiber_scaling_finset_sum Finset.univ c) ^ 2 = 0 := le_antisymm h2 this
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h3
  rw [Fintype.card_fin] at h1
  have aev_102 : ∀ i : Fin F.S.r, (F.σ i).toNNReal = E.A * s i := by
    intro i
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (h_le_6533 i), Real.coe_toNNReal _ (div_nonneg (h_le_6533 i) h_ne_zero_861.le)]
    field_simp
  have hτ : weight_sequence_function F = E.A • prime_power_fiber_scaling_finset_sum Finset.univ b := by
    rw [com_125.smul_finset_sum_character]
    unfold weight_sequence_function
    congr 1
    funext i
    rw [aev_102 i, ← smul_smul]
  have hu : F.u = E.A • prime_power_fiber_scaling_finset_sum Finset.univ a := rfl
  have h_loc_11646 : weight_sequence_element_2 F = E.A • prime_power_fiber_scaling_finset_sum Finset.univ a' := rfl
  have hX : F.u ⊞₂ weight_sequence_function F = E.A • (prime_power_fiber_scaling_finset_sum Finset.univ a ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ b) := by
    rw [hu, hτ, smul_metric_cone_box]
  have hX' : weight_sequence_element_2 F ⊞₂ weight_sequence_function F = E.A • (prime_power_fiber_scaling_finset_sum Finset.univ a' ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ b) := by
    rw [h_loc_11646, hτ, smul_metric_cone_box]
  rw [hX, hX', MetricCone.dist_smul_smul_1]
  have h_loc_16003 := dist_triangle (prime_power_fiber_scaling_finset_sum Finset.univ a ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ b) (prime_power_fiber_scaling_finset_sum Finset.univ c)
    (prime_power_fiber_scaling_finset_sum Finset.univ a' ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ b)
  rw [dist_comm (prime_power_fiber_scaling_finset_sum Finset.univ c), h_le_6587, add_zero] at h_loc_16003
  have h0 := dist_nonneg (x := prime_power_fiber_scaling_finset_sum Finset.univ a ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ b) (y := prime_power_fiber_scaling_finset_sum Finset.univ a' ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ b)
  have hsq : dist (prime_power_fiber_scaling_finset_sum Finset.univ a ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ b) (prime_power_fiber_scaling_finset_sum Finset.univ a' ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ b) ^ 2 ≤
      dist (prime_power_fiber_scaling_finset_sum Finset.univ a ⊞₂ prime_power_fiber_scaling_finset_sum Finset.univ b) (prime_power_fiber_scaling_finset_sum Finset.univ c) ^ 2 :=
    pow_le_pow_left₀ h0 h_loc_16003 2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (hsq.trans h1) (sq_nonneg _)

end AdelicIntegration_1

open AdelicIntegration_1 in
theorem distribution_error_lower_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.WeightSequenceData, E.galois_weight_bound_1 F.m F.r (E.Z ^ k')⁻¹ (E.frame_vanishing_and_independence F.v) →
      E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (F.u ⊞₂ ArithmeticDistribution.weight_sequence_function F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.exists_fixed_tripotent_of_idempotent (ArithmeticDistribution.weight_sequence_element_2 F ⊞₂ ArithmeticDistribution.weight_sequence_function F)) := by
  intro k
  obtain ⟨c₁, h₁⟩ := AdelicIntegration_1.constant_radius_family_estimate (L := L)
  obtain ⟨c₂, h₂⟩ := BlowupSequenceOpenCover.exists_uniform_different_bound_1 (L := L)
  refine ⟨0, c₁ + c₂ + 2 * k + 10, ?_⟩
  intro E hE F _
  have hd := h₁ E (hE.mono (by omega)) F
  have hB := h₂ E (hE.mono (by omega)) F.m (F.S.N 0) (E.frame_vanishing_and_independence F.v) (F.X.X 0) F.exists_uniform_encoding_bounds (uniform_initial_coordinate F)
  obtain ⟨hcR, hZc, -⟩ := hE
  set x := F.u ⊞₂ ArithmeticDistribution.weight_sequence_function F with hx
  set x' := ArithmeticDistribution.weight_sequence_element_2 F ⊞₂ ArithmeticDistribution.weight_sequence_function F with hx'
  have hb := valuation_le_fixed_point_bound E F.B x x'
  have h_mem_2130 : dist x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation ≤ dist x x' := Ari_102.Mri_100.dist_normalize_le_of_zero (com_125.Field.PlaceMeasure_4.diagonal_mass_eq_one E.w.toMaskedCoefficientBounds) x x'
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have h_loc_22210 : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ E.sc.T := by linarith
  have adj_101 : (0 : ℝ) < E.sc.T := by linarith
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [BlowupSequenceOpenCover.A, Real.coe_toNNReal _ (mul_nonneg h_ne_zero_1056.le h_diff.le)]
  have h_lt_1098 : E.Z ^ (2 * k + 4) ≤ E.sc.T := (pow_le_pow_right₀ map_zeta_ratio (by omega)).trans hZc
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ map_zeta_ratio (by omega)).trans h_lt_1098
  have hr : (F.S.r : ℝ) ≤ E.sc.T := by
    rw [F.r_eq]; exact ((Nat.cast_le.2 F.r_le).trans F.index_le_scale).trans hZT
  have he0 : 0 < E.sc.e := E.sc.ramification_index_pos
  have he : E.sc.e * E.sc.T ^ 8 ≤ 1 := by
    have h1 : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
    have h2 : E.sc.T ^ 8 ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ pol_110 (by omega)
    calc E.sc.e * E.sc.T ^ 8 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ E.nat_matrix_to_real :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have form_nonneg_of_mem : 0 ≤ isi_100 F.B := dist_nonneg
  have hnB : isi_100 F.B ≤ E.Z := (pow_le_pow_iff_left₀ form_nonneg_of_mem h_diff.le two_ne_zero).1 hB
  set D := dist x x' with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have analytic_norm_bound_eq : D ^ 2 ≤ (E.g.β * E.Z) ^ 2 * (240 * F.S.r * E.sc.e * E.sc.T ^ 4) := by
    calc D ^ 2 ≤ _ := hd
      _ = _ := by rw [hA]; ring
  have h2 : 2 * isi_100 F.B * dist x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation ≤ 2 * E.Z * D := by
    have := mul_le_mul hnB h_mem_2130 dist_nonneg h_diff.le
    nlinarith
  have hM : 960 * E.Z ^ (2 * k + 4) * F.S.r * E.sc.e * E.sc.T ^ 4 ≤ 1 := by
    have h_loc_5403 : (960 : ℝ) ≤ E.sc.T ^ 2 := by nlinarith
    calc 960 * E.Z ^ (2 * k + 4) * F.S.r * E.sc.e * E.sc.T ^ 4 ≤
          E.sc.T ^ 2 * E.sc.T * E.sc.T * E.sc.e * E.sc.T ^ 4 := by gcongr
      _ = E.sc.e * E.sc.T ^ 8 := by ring
      _ ≤ 1 := he
  have h3 : 2 * E.Z * D ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    set w := (E.Z ^ k)⁻¹ with hw
    have hw0 : 0 < w := by positivity
    have h_loc_10036 : (E.Z ^ k) ^ 2 * w ^ 2 = 1 := by
      rw [← mul_pow, hw, mul_inv_cancel₀ (by positivity), one_pow]
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
    calc (2 * E.Z * D) ^ 2 = 4 * E.Z ^ 2 * D ^ 2 := by ring
      _ ≤ 4 * E.Z ^ 2 * ((E.g.β * E.Z) ^ 2 * (240 * F.S.r * E.sc.e * E.sc.T ^ 4)) := by gcongr
      _ = E.g.β ^ 2 * (960 * ((E.Z ^ k) ^ 2 * E.Z ^ 4) * F.S.r * E.sc.e * E.sc.T ^ 4) * w ^ 2 := by
        linear_combination (-(960 * E.g.β ^ 2 * E.Z ^ 4 * F.S.r * E.sc.e * E.sc.T ^ 4)) * h_loc_10036
      _ ≤ E.g.β ^ 2 * 1 * w ^ 2 := by
        gcongr
        rw [show (E.Z ^ k) ^ 2 * E.Z ^ 4 = E.Z ^ (2 * k + 4) by ring]
        exact hM
      _ = (E.g.β * w) ^ 2 := by ring
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution

end
