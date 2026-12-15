module

public import P.ExistsPolynomialLiftWithSupport_M87576
public import P.ArithmeticIndicesPowerSeriesCondition_M80163
public import P.ExistsSmallRangeSequenceConstant_M12704
public import P.ArithmeticIndexLtBound_M88853
public import P.IntervalIndexUnique_M43692
public import P.BilinearFormLowerBound_M42036
public import P.PolarFamilyComparison_M02951
public import P.UniformizedPolarFamilyBound_M00967
public import P.BilinearDifferenceLeNormMulDist_M33987

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures.ArchimedeanPlace
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distinguished_vector_pairing_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
      (E.A : ℝ) * isi_100 F.distinguished_filtration ^ 2 - E.g.β * (E.Z ^ k)⁻¹ ≤ (E.A : ℝ) * matrix_family_bilinear_form F.distinguished_filtration (distinguished_measure_vector F) := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := ArithmeticMeasures_1.exists_small_range_sequence_constant (L := L)
  obtain ⟨c₂, hc₂⟩ := PrimePlaceMeasure_1.matrix_family_lower_bound hH (k + κ + 1)
  refine ⟨c₁ + c₂, ?_⟩
  intro E hE F hM
  classical
  have hq₁ : ExtendedRiemannHypothesis_1.SmallRangeSequence E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have h_loc_14487 := hc₂ E (hE.mono (by omega)) F
  have hXs : siegel_uniformization_1 (fun ω k' => F.sequence_index_bound k' ω) :=
    FiniteMeasureModels.uniformization_right (E := F.X) (E' := fun ω k' => F.sequence_index_bound k' ω) F.eventually_norm_sub_fderiv_le_second_variable
  have h_loc_3096 : ∀ k', siegel_uniformization_1 (F.sequence_index_bound k') := (joint_iff_marginals_and_independence (E := F.sequence_index_bound)).mp hXs |>.1
  have inertia_action_of_finite_order : ∀ a : galois_weight_type L, galois_weight_type.power_series_evaluation_condition E.g F.m a → ExtendedRiemannHypothesis_1.SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B F.m a :=
    fun a h => ⟨F.one_le_m, F.m_le_n, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, h⟩
  have h_loc_2078 := inertia_action_of_finite_order _ (ArithmeticMeasures_1.arithmetic_indices_power_series_condition F)
  have hTs := inertia_action_of_finite_order _ (ArithmeticMeasures_1.arithmetic_indices_evaluation F)
  have h_le_2894 : ∀ j, mem_polar_cone_1 (E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j)) := fun j => E.ℛ.preserved_under_nonneg_shift _ h_loc_2078 hq₁ (h_loc_3096 j)
  have definable_irreducible_chart_criterion : ∀ j, bou_100 (F.sequence_index_bound j) (E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j)) := fun j => E.ℛ.fix _ h_loc_2078 hq₁ (h_loc_3096 j)
  have hsN : ∀ j, mem_polar_cone_1 (E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound j)) := fun j => E.ℛ.preserved_under_nonneg_shift _ hTs hq₁ (h_loc_3096 j)
  have hsF : ∀ j, bou_100 (F.sequence_index_bound j) (E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound j)) := fun j => E.ℛ.fix _ hTs hq₁ (h_loc_3096 j)
  have h1 : matrix_family_bilinear_form F.distinguished_filtration (distinguished_measure_vector F) =
      ∑ j, matrix_family_bilinear_form (E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j)) (E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound j)) :=
    ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.polar_family_comparison_1 hXs _ _ h_le_2894 hsN definable_irreducible_chart_criterion hsF
  have h2 : isi_100 F.distinguished_filtration ^ 2 = ∑ j, isi_100 (E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j)) ^ 2 := by
    rw [← MetricCone.pairing_self_eq_norm_sq]
    rw [show F.distinguished_filtration = prime_power_fiber_scaling_finset_sum Finset.univ fun j => E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j) from rfl]
    rw [ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.polar_family_comparison_1 hXs _ _ h_le_2894 h_le_2894 definable_irreducible_chart_criterion definable_irreducible_chart_criterion]
    simp only [MetricCone.pairing_self_eq_norm_sq]
  have h3 : ∑ j, isi_100 (E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j)) ^ 2 ≤
      ∑ j, matrix_family_bilinear_form (E.ℛ.pow_100 F.y F.q₁ (F.sequence_index_bound j)) (E.ℛ.pow_100 F.s F.q₁ (F.sequence_index_bound j)) +
        (F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹ := by
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_loc_14487 j
    rw [Finset.sum_sub_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
  have h_diff : (0 : ℝ) < E.Z := by linarith
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_lt_1098 : 0 < E.Z ^ k := pow_pos h_diff k
  have h_le_1571 : 0 < E.Z ^ κ := pow_pos h_diff κ
  have hlo_102 : E.Z * ((F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have he : E.Z * ((F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹) = (F.M : ℝ) / E.Z ^ κ * (E.Z ^ k)⁻¹ := by
      rw [pow_add, pow_add, pow_one]
      field_simp
    rw [he]
    calc (F.M : ℝ) / E.Z ^ κ * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := by
          gcongr
          exact (div_le_one h_le_1571).2 hM
      _ = (E.Z ^ k)⁻¹ := one_mul _
  rw [h1, h2, hA]
  have e1 := mul_le_mul_of_nonneg_left h3 (le_of_lt (mul_pos h_ne_zero_1056 h_diff))
  have e2 := mul_le_mul_of_nonneg_left hlo_102 h_ne_zero_1056.le
  nlinarith [e1, e2]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.GlobalFieldMeasures.ArchimedeanPlace

end
