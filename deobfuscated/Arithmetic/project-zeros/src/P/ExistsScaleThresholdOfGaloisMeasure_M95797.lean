module

public import P.EqZeroOfGridVanishing_M91130
public import P.ConcatenateEqFiniteBallProfile_M69944
public import P.SiegelScaleEstimate_M48164
public import P.TransformEqIffRestrictionEq_M82399
public import P.InvariantPairEstimate_M07945
public import P.UniformizationOfBijectiveAction_M14048
public import P.BoundedWeightedFamilyEstimate_M60266
public import P.PrimeMeasureFiniteSetBound_M98130
public import P.FiniteResidueFamilyEstimate_M86573
public import P.ExistsProjectionScaleThresholds_M08609
public import P.CombinedErrorLeSixthError_M58936

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

theorem exists_scale_threshold_of_galois_measure (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∀ BoundedProjectionData : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c : ℕ,
    ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ) [NeZero N],
    ∀ hS : ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, com_125.profile_comparison sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.InvariantPairApproximation sc q (a φ),
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), weight_encoding_condition BoundedProjectionData 𝓔 N →
      (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * sc.T ^ 4 ≤ 2 ^ e →
      Le (translate_weight_coordinates 𝓔 N (2 ^ e)) (siegel_family_average (nonnegative_scale_2 h) (κ * ⌈(nonnegative_scale_2 h : ℝ) * sc.G ^ 2⌉₊) fun v =>
          complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : NormalizedWeightCoordinates κ m => 2 ^ e) v 0 (complex_period_condition.invariant_family_of_approximations (Q := fun _ : NormalizedWeightCoordinates κ m => q) 0 fun α => J₀ α.1))
        (SurjectiveParabolicLieEndomorphism (w := w) 𝓔 N (nonnegative_scale_2 h) R) (prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
  obtain ⟨h_arg_1804, hA⟩ := FiniteWeightBounds.prime_measure_finite_set_bound hH
  obtain ⟨h_arg_10854, hB⟩ := FiniteWeightBounds.finite_residue_family_estimate hH
  obtain ⟨h_arg_4546, hF⟩ := FiniteWeightBounds.exists_projection_scale_thresholds hH
  refine ⟨max h_arg_1804 (max h_arg_10854 h_arg_4546), fun ce hce BoundedProjectionData => ?_⟩
  obtain ⟨CA, hA⟩ := hA ce (le_trans (le_max_left _ _) hce) BoundedProjectionData
  obtain ⟨finite_size_condition_1, hB⟩ := hB ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce) BoundedProjectionData
  obtain ⟨polynomial_index_type_3, hF⟩ := hF ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce) BoundedProjectionData
  refine ⟨max CA (max finite_size_condition_1 polynomial_index_type_3), fun C hC => ?_⟩
  obtain ⟨isa_101, hA⟩ := hA C (le_trans (le_max_left _ _) hC)
  obtain ⟨coordinate_transform, hB⟩ := hB C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC)
  obtain ⟨cF, hF⟩ := hF C (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC)
  refine ⟨max 2 (max isa_101 (max coordinate_transform cF)), ?_⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ hS e q _ he lie_bracket_eq_zero_of_ne hq hq' a ha J₀ 𝓔 hE hN
  have h_loc_24499 : isa_101 ≤ max 2 (max isa_101 (max coordinate_transform cF)) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_loc_13642 : coordinate_transform ≤ max 2 (max isa_101 (max coordinate_transform cF)) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hcF : cF ≤ max 2 (max isa_101 (max coordinate_transform cF)) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have nor_101 : 2 ≤ max 2 (max isa_101 (max coordinate_transform cF)) := le_max_left _ _
  have ind_103 := fun v wed_100 => hA _ h_loc_24499 B x w sc h η ε Θ m κ kl linear_approximation_filter N R hS e q he lie_bracket_eq_zero_of_ne hq hq' a ha J₀ 𝓔 hE hN v wed_100
  have h_loc_576 := fun v wed_100 => hB _ h_loc_13642 B x w sc h η ε Θ m κ kl linear_approximation_filter N R hS e q he lie_bracket_eq_zero_of_ne hq hq' a ha J₀ 𝓔 hE hN v wed_100
  have h_loc_7869 := fun v wed_100 => hF _ hcF B x w sc h η ε Θ m κ kl linear_approximation_filter N R hS e q he lie_bracket_eq_zero_of_ne hq hq' a ha J₀ 𝓔 hE hN v wed_100
  have h_loc_15324 : ∀ i : Fin 3, marked_fiber_triple i = some (-1) ∨ marked_fiber_triple i = some (-2) ∨ marked_fiber_triple i = none := by
    intro i
    fin_cases i <;> simp [marked_fiber_triple]
  have log_height_linear_family : 0 < h := hS.hh
  have hϖ : 0 < nonnegative_scale_2 h := Real.toNNReal_pos.mpr (by positivity)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  have h_loc_22210 : (100 : ℝ) ≤ sc.T :=
    le_trans (by calc (100 : ℝ) = 10 ^ 2 := by norm_num
                    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hS.exists_small_power_specialization.1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_loc_22210
  have adj_101 : (0 : ℝ) ≤ sc.T := le_trans zero_le_one pol_110
  have h_loc_2794 : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ pol_110 nor_101) hS.exists_normal_closure_valuations.scale_pow_le_2
  have hbase : ((nonnegative_scale_2 h : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have h_le_3822 : sc.T ≤ ((nonnegative_scale_2 h : ℝ≥0) : ℝ) := by
    rw [hbase]
    nlinarith [mul_le_mul_of_nonneg_left h_loc_22210 adj_101]
  have hnum := FiniteWeightBounds.combined_error_le_sixth_error sc hS.exists_small_power_specialization _ h_le_3822
  unfold SurjectiveParabolicLieEndomorphism siegel_family_average
  refine ExtendedRiemannHypothesis_1.FiniteIndexData.family_le_mono (ExtendedRiemannHypothesis_1.FiniteIndexData.le_smul (ExtendedRiemannHypothesis_1.FiniteIndexData.indexed_action_comparison zero_one_two_injective exists_ad_nilpotent_eigenvector_of_row_pairings (by norm_num) hϖ
    (fun i => ind_103 (marked_fiber_triple i) (h_loc_15324 i)) (fun i => h_loc_576 (marked_fiber_triple i) (h_loc_15324 i))
    (fun i => h_loc_7869 (marked_fiber_triple i) (h_loc_15324 i))) 3) ?_
  push_cast
  linarith

end ExtendedRiemannHypothesis_1.Base.FiniteMeasure_2
