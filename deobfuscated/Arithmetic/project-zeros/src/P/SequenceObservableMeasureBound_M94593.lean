module

public import P.ExistsPolynomialLiftWithSupport_M87576
public import P.ArithmeticIndicesPowerSeriesCondition_M80163
public import P.ExistsSmallRangeSequenceConstant_M12704
public import P.ConeNormEqDistZero_M03623
public import P.IntervalIndexUnique_M43692
public import P.BilinearFormLowerBound_M42036
public import P.UniformizedPolarFamilyBound_M00967
public import P.BilinearDifferenceLeNormMulDist_M33987
public import P.DistNormalizeLeOfZero_M88122

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sequence_observable_measure_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : characteristic_locus → mem_of_coordinate_extension E.w.D F.q,
      siegel_uniformization_1 (fun ω => (X₀ ω, fun k => F.sequence_index_bound k ω)) →
      E.S.b (evaluate_weight_sequence F X₀) (E.field_to_space (E.ℛ.pow_100 F.residue_factors_through_zmod F.q X₀ ⊞₂ distinguished_measure_vector F)) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (evaluate_weight_sequence F X₀) (E.field_to_space (residue_relative_derivation F X₀)) := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := ArithmeticMeasures_1.exists_small_range_sequence_constant (L := L)
  obtain ⟨c₂, hc₂⟩ := ArithmeticMeasures_1.weight_sequence_norm_bound (L := L) κ
  refine ⟨c₁ + c₂ + κ + k + 8, ?_⟩
  intro E hE F hM X₀ hU
  classical
  have hcR : c₁ + c₂ + κ + k + 8 ≤ E.nat_matrix_to_real := hE.1
  have hZc : E.Z ^ (c₁ + c₂ + κ + k + 8) ≤ E.sc.T := hE.2.1
  have hm1 : 1 ≤ F.m := F.one_le_m
  have hmn : F.m ≤ E.sc.n := F.m_le_n
  have hq₁ : ExtendedRiemannHypothesis_1.SmallRangeSequence E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have h_loc_24771 : isi_100 (evaluate_weight_sequence F X₀) ≤ 2 * E.Z ^ κ * E.sc.T := hc₂ E (hE.mono (by omega)) F hM X₀ hU
  have h_le_5730 : siegel_uniformization_1 X₀ := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E := X₀) (E' := fun ω k => F.sequence_index_bound k ω) hU
  have hXs : siegel_uniformization_1 (fun ω k => F.sequence_index_bound k ω) := FiniteMeasureModels.uniformization_right (E := X₀) (E' := fun ω k => F.sequence_index_bound k ω) hU
  have h_loc_10636 := (uniform_pair_iff (E := X₀) (E' := fun ω k => F.sequence_index_bound k ω)).mp hU |>.2.2
  have h_loc_3096 : ∀ k', siegel_uniformization_1 (F.sequence_index_bound k') := (joint_iff_marginals_and_independence (E := F.sequence_index_bound)).mp hXs |>.1
  have inertia_action_of_finite_order : ∀ a : galois_weight_type L, galois_weight_type.power_series_evaluation_condition E.g F.m a → ExtendedRiemannHypothesis_1.SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m a :=
    fun a h => ⟨hm1, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h⟩
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_ne_zero_861 : (0 : ℝ) < (E.A : ℝ≥0) := by rw [hA]; positivity
  have h_lt_49 : F.residue_factors_through_zmod = F.exists_rational_intertwiner_of_weight_vanishing + F.c := ArithmeticMeasures_1.arithmetic_index_eq_add F
  have h_loc_4816 : galois_weight_type.power_series_evaluation_condition E.g F.m F.residue_factors_through_zmod := by
    refine NumberFieldDistributions.NumberFieldMeasures_1.frame_power_series_condition_1 E (fun τ j k' => ?_) (fun τ j k' => ?_) (fun τ j k' hk' => ?_)
    · simp only [BlowupSequenceOpenCover.prime_data_of_galois_weights]
      split_ifs
      · exact Real.toNNReal_le_one.mpr ((div_le_one h_ne_zero_861).mpr (F.sigma_le_beta_mul_z k'))
      · exact zero_le
    · simp only [BlowupSequenceOpenCover.prime_data_of_galois_weights]
      split_ifs with h1 h2
      · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.scale_witness (Nat.le_succ k')) h_ne_zero_861.le)
      · exact absurd ⟨h1.1, h1.2.1, by omega⟩ h2
      · exact zero_le
      · exact le_refl _
    · simp only [BlowupSequenceOpenCover.prime_data_of_galois_weights]
      have : ¬ k' < F.r := by have := F.r_le; omega
      simp [this]
  have h_loc_2794 := inertia_action_of_finite_order _ (ArithmeticMeasures_1.weight_sequence_evaluation_condition F)
  have hme_102 := inertia_action_of_finite_order _ (ArithmeticMeasures_1.galois_power_series_condition F)
  have hTs := inertia_action_of_finite_order _ (ArithmeticMeasures_1.arithmetic_indices_evaluation F)
  have h_loc_6865 : ExtendedRiemannHypothesis_1.SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m (F.exists_rational_intertwiner_of_weight_vanishing + F.c) := h_lt_49 ▸ inertia_action_of_finite_order _ h_loc_4816
  have hd : dist (E.ℛ.pow_100 F.residue_factors_through_zmod F.q X₀) (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q X₀ ⊞₂ E.ℛ.pow_100 F.c F.q X₀) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [h_lt_49]
    exact ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.coordinate_extension_uniformization_2 E.ℛ (by omega) h_loc_2794 hme_102 h_loc_6865 F.adm h_le_5730
  have : E.w.W.IsDense := E.w.toExt.is_dense_of_hypotheses
  have hsN : mem_polar_cone_1 (distinguished_measure_vector F) :=
    ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.polar_cone_of_bounded_parameters hXs _ (fun k' => E.ℛ.preserved_under_nonneg_shift _ hTs hq₁ (h_loc_3096 k')) (fun k' => E.ℛ.fix _ hTs hq₁ (h_loc_3096 k'))
  have hsF : bou_100 (fun ω k' => F.sequence_index_bound k' ω) (distinguished_measure_vector F) :=
    ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.bounded_parameter_set_family hXs _ (fun k' => E.ℛ.preserved_under_nonneg_shift _ hTs hq₁ (h_loc_3096 k')) (fun k' => E.ℛ.fix _ hTs hq₁ (h_loc_3096 k'))
  have haF : bou_100 X₀ (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q X₀) := E.ℛ.fix X₀ h_loc_2794 F.adm h_le_5730
  have hcF : bou_100 X₀ (E.ℛ.pow_100 F.c F.q X₀) := E.ℛ.fix X₀ hme_102 F.adm h_le_5730
  have twisted_real_part_cosine_bound := (indep_dist_and_assoc h_loc_10636.symm hsN hsF haF hcF).2
  have exists_ad_nilpotent_eigenvector_of_row_pairings : residue_relative_derivation F X₀ = distinguished_measure_vector F ⊞₂ (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q X₀ ⊞₂ E.ℛ.pow_100 F.c F.q X₀) := by
    unfold residue_relative_derivation
    rw [MetricCone.binary_sum_comm (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q X₀) (distinguished_measure_vector F), twisted_real_part_cosine_bound]
  have hP : dist (E.ℛ.pow_100 F.residue_factors_through_zmod F.q X₀ ⊞₂ distinguished_measure_vector F) (residue_relative_derivation F X₀) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings, MetricCone.binary_sum_comm (E.ℛ.pow_100 F.residue_factors_through_zmod F.q X₀) (distinguished_measure_vector F)]
    calc _ ≤ dist (distinguished_measure_vector F) (distinguished_measure_vector F) + dist (E.ℛ.pow_100 F.residue_factors_through_zmod F.q X₀) (E.ℛ.pow_100 F.exists_rational_intertwiner_of_weight_vanishing F.q X₀ ⊞₂ E.ℛ.pow_100 F.c F.q X₀) :=
          MetricCone.dist_translate_scaled_sum _ _ _ _
      _ ≤ _ := by rw [dist_self, zero_add]; exact hd
  have h_loc_18941 : Ari_102.paired_integrals_eq_diagonal (E.w.toMaskedCoefficientBounds.W.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact E.w.toMaskedCoefficientBounds.W.mass
  set u₁ := E.ℛ.pow_100 F.residue_factors_through_zmod F.q X₀ ⊞₂ distinguished_measure_vector F with hu₁
  set finite_index_system_data := residue_relative_derivation F X₀ with hu₂
  have hv₁ : E.S.exists_alg_closed_valuation_extension.compact_chart_density_gluing (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (E.A • u₁)) = 0 := (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties _ 0).2.1
  have hv₂ : E.S.exists_alg_closed_valuation_extension.compact_chart_density_gluing (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (E.A • finite_index_system_data)) = 0 := (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties _ 0).2.1
  have hn : dist (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (E.A • u₁)) (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (E.A • finite_index_system_data)) ≤
      (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    calc dist (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (E.A • u₁)) (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (E.A • finite_index_system_data)) ≤ dist (E.A • u₁).exists_maximal_ideal_of_valuation (E.A • finite_index_system_data).exists_maximal_ideal_of_valuation :=
          (E.S.exists_alg_closed_valuation_extension.filtration_projection_properties _ _).1
      _ ≤ dist (E.A • u₁) (E.A • finite_index_system_data) := Ari_102.Mri_100.dist_normalize_le_of_zero h_loc_18941 _ _
      _ = (E.A : ℝ) * dist u₁ finite_index_system_data := MetricCone.dist_smul_smul _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (NNReal.coe_nonneg _)
  have hb := com_125.PrimeBoundParameters.bilinear_difference_le_norm_mul_dist E.S.exists_alg_closed_valuation_extension (evaluate_weight_sequence F X₀) hv₁ hv₂
  have h_mem_2130 : isi_100 (evaluate_weight_sequence F X₀).exists_maximal_ideal_of_valuation ≤ isi_100 (evaluate_weight_sequence F X₀) := Ari_102.Mri_100.size_le_of_bounded_filtration h_loc_18941 (evaluate_weight_sequence F X₀)
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ map_zeta_ratio (by omega : c₁ + c₂ + κ + k + 8 ≠ 0)).trans hZc
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
  have he0 : 0 ≤ E.sc.e := E.sc.ramification_index_pos.le
  have h_lt_1098 : 0 < E.Z ^ k := by positivity
  have h2 : 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 ≤ E.sc.T ^ E.nat_matrix_to_real := by
    calc 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 ≤ E.sc.T * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 := by
          gcongr; linarith
      _ = E.sc.T ^ (κ + k + 5) := by ring
      _ ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : E.sc.e * E.sc.T ^ E.nat_matrix_to_real ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  have h_loc_3471 : 2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2)) ≤ (E.Z ^ k)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ h_lt_1098]
    have h1 : E.Z ^ (κ + 1 + k) ≤ E.sc.T ^ (κ + 1 + k) := pow_le_pow_left₀ (by linarith) hZT _
    calc 2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2)) * E.Z ^ k
        = 2 * E.Z ^ (κ + 1 + k) * E.sc.T ^ 3 * E.sc.e := by ring
      _ ≤ 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 * E.sc.e := by gcongr
      _ ≤ E.sc.T ^ E.nat_matrix_to_real * E.sc.e := mul_le_mul_of_nonneg_right h2 he0
      _ ≤ 1 := by linarith [h3]
  have hfin : isi_100 (evaluate_weight_sequence F X₀).exists_maximal_ideal_of_valuation * dist (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (E.A • u₁)) (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (E.A • finite_index_system_data)) ≤
      E.g.β * (E.Z ^ k)⁻¹ := by
    calc isi_100 (evaluate_weight_sequence F X₀).exists_maximal_ideal_of_valuation * dist (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (E.A • u₁)) (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (E.A • finite_index_system_data))
        ≤ (2 * E.Z ^ κ * E.sc.T) * ((E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) :=
          mul_le_mul (h_mem_2130.trans h_loc_24771) hn dist_nonneg (by positivity)
      _ = E.g.β * (2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2))) := by rw [hA]; ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left h_loc_3471 h_ne_zero_1056.le
  have hb' := (abs_le.mp hb).2
  show E.S.exists_alg_closed_valuation_extension.b (evaluate_weight_sequence F X₀) (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (E.A • u₁)) - E.g.β * (E.Z ^ k)⁻¹ ≤
    E.S.exists_alg_closed_valuation_extension.b (evaluate_weight_sequence F X₀) (E.S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (E.A • finite_index_system_data))
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures

end
