module
public import P.RationalMatrixAlgebraConditions_M09698
import P.HeightBoundOfDegreewiseEstimate_M71475
import P.ApproximationEqOfCoordinatesEq_M88041
import P.CommonModulusFamilyEstimate_M85816
import P.PairingValuationMatrixZero_M16491
import P.ScaledBoxComparison_M65648
import P.LiftChangeIndex_M15384
import P.ExistsUniformResidueBound_M16323
import P.ExistsUniformAuxiliaryThreshold_M73646
import P.ExistsCommonModulusMeasureBounds_M77057
import P.ExistsExponentialCountingParameters_M07653

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ResidueDensity_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem ske_100 (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, valuation_range * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : characteristic_locus → EquivariantDomainMap 𝓔 N) (D : characteristic_locus → (NormalizedWeightCoordinates κ m → ZMod N₁)), siegel_uniformization_1 (fun o => (X₀ o, D o)) →
    ∀ u : w.A.M.F, u.mul_volume_ball_le_lintegral_of_circle_average = 0 → bou_100 X₀ u →
      matrix_family_bilinear_form ((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y fun o => twist_equivariant_map (X₀ o) (D o)) u ≤
        prime_power_residue_family_condition.neg_mul_error_bound sc 4 * isi_100 u := by
  obtain ⟨BoundedProjectionData, cs, hS2⟩ := FinsetMeasure_1.exists_uniform_modulus_approximation hH
  obtain ⟨ChainMatrixConditions, cf, dimension_eq_1⟩ := PrimeMeasureDensity.common_modulus_family_estimate_2 hH
  obtain ⟨FilteredCoefficientConditions, cm, hM⟩ := ResidueFiberMeasure.exists_common_modulus_shift_bounds hH
  obtain ⟨BoundedCoefficientFamily, complex_of_rooted_direction_system, hX⟩ := ResiduePushforward.exists_common_modulus_measure_bounds hH
  obtain ⟨ce, hE⟩ := ModularLogCardinality.exists_uniform_residue_bound
  refine ⟨BoundedProjectionData + ChainMatrixConditions + FilteredCoefficientConditions + BoundedCoefficientFamily, cs + cf + cm + complex_of_rooted_direction_system + ce + 11, ?_⟩
  intro w sc g h_le_4956 ε Θ r κ m N lie_103 ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_mem_1343 h_loc_15062 Q h_ne_zero_368 h_loc_3705 h_le_3344 J N₁ h_ne_zero_1081 hN₁ hN₁' X₀ D
    hXD u hu0 hu
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨B', h_loc_369⟩ := ResidueIntegral_2.scaled_box_comparison (Q := Q) X₀ D hXD
  obtain ⟨hUX, h_arg_9070, h_le_8600, h_ne_zero_334, h_arg_12754, hi₁, hi₂, hf₁, hf₂⟩ := ResidueIndexCount.lift_change_index X₀ D B' h_loc_369
  have hQ' : ∀ c' : ℕ, c' ≤ cs + cf + cm + complex_of_rooted_direction_system + ce + 11 → ∀ i, valuation_range * sc.T ^ c' ≤ Q i :=
    fun c' hc' i => valuation_range_pow_le_of_le sc (Nat.cast_nonneg _) hc' (h_loc_3705 i)
  have h_loc_10516 : ((ChainMatrixConditions : ℝ) / ε) ^ r * sc.T ^ cf ≤ N₁ := by
    have h1 := scale_product_mono (C := BoundedProjectionData + ChainMatrixConditions + FilteredCoefficientConditions + BoundedCoefficientFamily) (C' := ChainMatrixConditions) (c := cs + cf + cm + complex_of_rooted_direction_system + ce + 11)
      (c' := cf + 11) (r := r) sc hS.ε_pos (by omega) (by omega)
    have h2 := hS.eight_le_level
    set A : ℝ := ((ChainMatrixConditions : ℝ) / ε) ^ r * sc.T ^ cf with hA
    have h_ne_zero_861 : 0 ≤ A := by
      have := hS.ε_pos
      positivity
    have e : ((ChainMatrixConditions : ℝ) / ε) ^ r * sc.T ^ (cf + 11) = A * sc.T ^ 10 * sc.T := by
      rw [hA]; ring
    rw [e] at h1
    have h3 : A * sc.T ^ 10 * sc.T ≤ 2 * N₁ * sc.T ^ 10 := by linarith
    have hp : 0 < sc.T ^ 10 := by positivity
    have h4 : (A * sc.T) * sc.T ^ 10 ≤ (2 * N₁) * sc.T ^ 10 := by linarith
    have h5 : A * sc.T ≤ 2 * N₁ := le_of_mul_le_mul_right h4 hp
    have h_loc_9767 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    nlinarith
  have hst := hS2 w sc g (h_le_4956.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega)) 𝓔 hinj valuation_range
    h_mem_1343 h_loc_15062 Q (hQ' cs (by omega)) h_le_3344 J B' (fun o => twist_equivariant_map (X₀ o) (D o)) hUX
  have orbit_height := hM w sc g (h_le_4956.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega)) 𝓔 hinj valuation_range
    h_mem_1343 h_loc_15062 Q (hQ' cm (by omega)) h_le_3344 J N₁ hN₁ hN₁' X₀ D B' h_loc_369
  have h_loc_8795 := (dimension_eq_1 w sc g (h_le_4956.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega)) 𝓔 hinj
    valuation_range h_mem_1343 h_loc_15062 Q (hQ' cf (by omega)) h_le_3344 J N₁ hN₁ h_loc_10516 X₀ D B' h_loc_369).1
  obtain ⟨hx0, h_loc_6434, hxF, eq_zero_of_rat_mul_integral, h_inj_66⟩ := hX w sc g (h_le_4956.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter
    (hS.mono (by omega) (by omega)) 𝓔 hinj valuation_range h_mem_1343 h_loc_15062 Q (hQ' complex_of_rooted_direction_system (by omega)) h_le_3344 J N₁ hN₁ hN₁' X₀ D B' h_loc_369
  obtain ⟨h_mem_2352, h_le_2196⟩ := hE (BoundedProjectionData + ChainMatrixConditions + FilteredCoefficientConditions + BoundedCoefficientFamily) sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono le_rfl (by omega)) 𝓔 hinj valuation_range
    h_mem_1343 h_loc_15062 Q h_le_3344
  have hd : dist (((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y fun o => twist_equivariant_map (X₀ o) (D o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') (((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y
            (fun o => combine_residue_families_1 (Q := fun α : NormalizedWeightCoordinates κ m => Q α.2) (q := fun _ => N₁) (scale_valuation_representation 1 (B' o) (X₀ o)) (D o))) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by
    have ht := dist_triangle (((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y fun o => twist_equivariant_map (X₀ o) (D o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
      ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => scale_valuation_representation 1 (B' o) (twist_equivariant_map (X₀ o) (D o))) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
      (((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y
            (fun o => combine_residue_families_1 (Q := fun α : NormalizedWeightCoordinates κ m => Q α.2) (q := fun _ => N₁) (scale_valuation_representation 1 (B' o) (X₀ o)) (D o))) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
    have h1 : dist (((combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y fun o => twist_equivariant_map (X₀ o) (D o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
      ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y (fun o => scale_valuation_representation 1 (B' o) (twist_equivariant_map (X₀ o) (D o))) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 := hst
    linarith
  have hΛ : (1 : ℝ) ≤ sc.T ^ (1 / 18 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have key := OppositeUnipotentFactorization.MeasureComparison.independent_extension_comparison w.A h_arg_9070 h_le_8600 h_ne_zero_334 h_arg_12754 hi₁ hi₂ hf₁ hf₂ (h_mem_2352 X₀ h_arg_9070) (h_le_2196 B' h_ne_zero_334)
    (h_le_2196 _ h_arg_12754) hx0 h_loc_6434 hxF eq_zero_of_rat_mul_integral h_inj_66 (by linarith [error_bound_nonneg sc 2]) (error_bound_nonneg sc 1) hΛ hd h_loc_8795 u hu0 hu
  exact key.trans (mul_le_mul_of_nonneg_right (ExponentialCounting.exists_exponential_counting_parameters sc h_le_4956.exists_small_power_specialization) (matrix_norm_nonneg u))

end ExtendedRiemannHypothesis_1.Filter.ResidueDensity_2
