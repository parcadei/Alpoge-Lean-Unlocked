module

public import P.TendstoCoeffSumSmul_M37836
public import P.CongruenceFamilyUniform_M27115
public import P.WeightSequenceBounds_M17198
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.FinsetSumCharacterCongr_M81169

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.FiniteResidueFamilies.PrimeMeasure_12
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem relative_differential_parameter_le_top {E : BlowupSequenceOpenCover L} (F : E.WeightSequenceData) : ∀ k ≤ F.S.r, F.S.N k ≤ F.S.N 0 := by
  have hP0 : 0 < F.S.P := Nat.pos_of_ne_zero (NeZero.ne _)
  intro k
  induction k with
  | zero => intro _; exact le_rfl
  | succ k ih =>
    intro hk
    refine le_trans ?_ (ih (by omega))
    rw [Local_1.ResidueConfigurations_1.rational_scale_bound.level_eq_mul_next F.S k (by omega)]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hP0 (Nat.pow_pos hP0))

theorem log_card_equivariant_maps_le (E : BlowupSequenceOpenCover L) (F : E.WeightSequenceData) (k : ℕ) (hk : k ≤ F.S.r) :
    Real.log (Fintype.card (mem_of_coordinate_extension E.w.D (F.S.N k))) ≤ E.Z ^ 8 := by
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have hP2 : (2 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.two_le
  have h_loc_13041 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have h_le_468 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_loc_9300 : F.S.N k ≤ E.top :=
    (relative_differential_parameter_le_top F k hk).trans ((Nat.le_mul_of_pos_right _ h_le_468).trans F.top_le)
  have lie_103 : (0 : ℝ) < F.S.N k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (F.S.N k))
  have hcard : (Fintype.card (mem_of_coordinate_extension E.w.D (F.S.N k)) : ℝ) = (F.S.N k : ℝ) ^ Fintype.card E.w.D := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    ring
  rw [hcard, Real.log_pow]
  have h_le_5243 : Real.log (F.S.N k) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P := by
    rw [← Real.log_pow]
    apply Real.log_le_log lie_103
    calc (F.S.N k : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast h_loc_9300
      _ = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [BlowupSequenceOpenCover.top]
  have h_loc_4147 : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ E.Z := by
    rw [← Real.log_pow]
    exact (Real.log_le_log (by positivity) h_loc_13041).trans
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_le_5078 : 0 ≤ Real.log E.P := Real.log_nonneg (by linarith)
  have h_lt_1105 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ map_zeta_ratio (by norm_num)
  have h_le_5337 : 2 * E.Z ^ 6 ≤ E.Z ^ 8 := by
    have h2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith [E.number_field_measure_eq]
    have abv_100 : 0 ≤ E.Z ^ 6 := by positivity
    have : E.Z ^ 8 = E.Z ^ 6 * E.Z ^ 2 := by ring
    rw [this]
    nlinarith
  calc (Fintype.card E.w.D : ℝ) * Real.log (F.S.N k)
      ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P) := by gcongr
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by gcongr
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 8 := by linarith

theorem projective_field_condition_weight (hH : Quantitative_1.galois_field_measure_condition L) : ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.WeightSequenceData,
    ∀ j < F.S.r, projective_point_field_condition E.w.toExt E.sc.T (wt F j) := by
  obtain ⟨c₁, h₁⟩ := FiniteResidueFamilies.flat (L := L) hH
  obtain ⟨c₂, h₂⟩ := BlowupSequenceOpenCover.joint_coordinate_measure (L := L) 8
  refine ⟨max c₁ c₂, fun E hE F j hj => ?_⟩
  obtain ⟨𝒦, h_loc_5357, hR, -⟩ := h₁ E (hE.mono (le_max_left _ _)) F
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_linIndep_34 : (F.S.r : ℝ) ≤ E.Z ^ 8 := by
    have : (F.S.r : ℝ) ≤ E.Z := by
      rw [F.r_eq]
      exact le_trans (by exact_mod_cast F.r_le) F.index_le_scale
    exact this.trans (le_self_pow₀ map_zeta_ratio (by norm_num))
  have hu := F.X.uniformization_of_basis_images F.S.r le_rfl
  have h_loc_19324 : siegel_uniformization_1 fun ω (i : Fin F.S.r) => F.X.X' i ω := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hu
  have hUV := FiniteMeasureModels.uniformization_right hu
  have hU : siegel_uniformization_1 fun ω => F.X.U ω := FiniteMeasureModels.uniformization_right hUV
  have hidx : ∀ i : Fin (F.S.r - (j + 1)), (i : ℕ) + (j + 1) < F.S.r := fun i => by
    have := i.isLt
    omega
  have mem_base_of_mem_dvr_localizations : ∀ k : Fin F.S.r, (E.A)⁻¹ * (F.σ k).toNNReal ≤ 1 := by
    intro k
    have hσ : (F.σ k).toNNReal ≤ E.A := Real.toNNReal_le_toNNReal (F.sigma_le_beta_mul_z k)
    rcases eq_or_ne E.A 0 with h0 | h0
    · simp [h0]
    · calc (E.A)⁻¹ * (F.σ k).toNNReal ≤ (E.A)⁻¹ * E.A := by gcongr
        _ = 1 := inv_mul_cancel₀ h0
  have ht := h₂ E (hE.mono (le_max_right _ _)) (ν := Fin (F.S.r - (j + 1))) (μ := Fin F.S.r) F.m'
    (fun i => F.e ((i : ℕ) + (j + 1))) (fun _ => F.S.nilpotent_period_map_det_norm_criterion)
    (fun i ω => F.X.U ω ⟨(i : ℕ) + (j + 1), hidx i⟩)
    (fun k => mem_of_coordinate_extension E.w.D (F.S.N k)) (fun k ω => F.X.X' k ω)
    (fun _ => 1) (fun k => (E.A)⁻¹ * (F.σ k).toNNReal)
    (by rw [Fintype.card_fin]; exact le_trans (by exact_mod_cast Nat.sub_le _ _) h_linIndep_34)
    (by rw [Fintype.card_fin]; exact h_linIndep_34)
    (fun i => ⟨le_trans F.one_le_m F.nat_abs_le_level_bound, F.index_le_scale_size, F.index_le_scale, PlaceFamily.FinitePlaceMeasure.weight_sequence_power_series_condition F _, F.small_range_sequence⟩)
    (fun i => ((joint_iff_marginals_and_independence (E := fun (i : Fin F.S.r) ω => F.X.U ω i)).1 hU).1 ⟨_, hidx i⟩)
    (fun k => ((joint_iff_marginals_and_independence (E := fun (i : Fin F.S.r) ω => F.X.X' i ω)).1 h_loc_19324).1 k)
    (fun k => log_card_equivariant_maps_le E F k k.isLt.le) (fun _ => le_rfl) mem_base_of_mem_dvr_localizations
  have heq : wt F j = (prime_power_fiber_scaling_finset_sum Finset.univ fun i : Fin (F.S.r - (j + 1)) =>
        (1 : ℝ≥0) • E.ℛ.pow_100 (F.e ((i : ℕ) + (j + 1))) F.S.nilpotent_period_map_det_norm_criterion (fun ω => F.X.U ω ⟨(i : ℕ) + (j + 1), hidx i⟩)) ⊞₂
      prime_power_fiber_scaling_finset_sum Finset.univ fun k : Fin F.S.r => ((E.A)⁻¹ * (F.σ k).toNNReal) • witt_lift_matrix_condition E.w.W (F.X.X' k) := by
    unfold wt tendsto_coeff_sum_smul
    congr 1
    · rw [PrimeAverages.sum_character_range_eq_univ h_loc_5357 (fun i hi => hR _ (by omega))]
      refine PrimeAverages.finset_sum_character_congr_1 (fun i _ => ?_)
      rw [one_smul, weight_sequence_value, dif_pos (hidx i)]
    · rw [WeightSequenceData.weight_sequence_field_element, PrimeAverages.smul_finset_sum_character]
      refine PrimeAverages.finset_sum_character_congr_1 (fun k _ => ?_)
      rw [smul_smul]
  rw [heq]
  exact ht.1

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticDistribution.FiniteResidueFamilies.PrimeMeasure_12

end
