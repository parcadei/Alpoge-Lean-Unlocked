module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.TwistBijective_M63784
public import P.Measure_ZMod_M05204
public import P.HeightBoundOfDegreewiseEstimate_M71475
public import P.SiegelUniformizationFstOfProd_M67785
public import P.IndepCoordRestrict_M21759

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem exists_common_modulus_family_bounds (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, valuation_range * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
      FiniteIndexData.specialized_height_data (FiniteIndexData.global_bound_of_projective_image 1 (combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100)) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  obtain ⟨BoundedProjectionData, cs, hs⟩ := SmallResidueSets.shift hH
  obtain ⟨FilteredCoefficientConditions, cm, hm⟩ := SmallResidueSets.small hH
  refine ⟨BoundedProjectionData + FilteredCoefficientConditions, cs + cm, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_mem_1343 h_loc_15062 Q _ h_loc_3705 h_le_3344 J
  refine hm w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega)) 𝓔 hinj valuation_range
    h_mem_1343 h_loc_15062 Q (fun i => valuation_range_pow_le_of_le sc (Nat.cast_nonneg _) (by omega) (h_loc_3705 i)) h_le_3344 J ?_
  intro N₁ _ hN₁ X D hXD
  have hle := FiniteIndexData.projective_image_relation (hs w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega))
    𝓔 hinj valuation_range h_mem_1343 h_loc_15062 Q (fun i => valuation_range_pow_le_of_le sc (Nat.cast_nonneg _) (by omega) (h_loc_3705 i)) h_le_3344 J N₁ hN₁) 1
  have h2 := hle.2 X D hXD
  have hD : siegel_uniformization_1 D := hXD.snd
  have h_loc_11894 : (FiniteIndexData.global_bound_of_projective_image 1 (FiniteIndexData.square_corner_bounds_map 1 id (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (NormalizedWeightCoordinates κ m → ZMod N₁)))).Y D = 0 := by
    show mat_100 w.A.toNormalizedMeasureAction 1 ((FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (NormalizedWeightCoordinates κ m → ZMod N₁)).Y D ⊞₂
      (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (D o)) = 0
    rw [one_smul]
    exact FiniteIndexData.local_mean_square_one_valuation (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (NormalizedWeightCoordinates κ m → ZMod N₁)) D hD
  rw [h_loc_11894, box_zero_eq_top, box_zero_eq_top] at h2
  exact h2

end ExtendedRiemannHypothesis_1.Filter
