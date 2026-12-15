module

public import P.EqZeroOfGridVanishing_M91130
public import P.MemBallIntervalIff_M72078
public import P.AdmissibleScaleOfSmallParameters_M09247
public import P.SeparatedScaleBounds_M23067
public import P.AnalyticMatrixBoundsMono_M00916
public import P.AnalyticMatrixBoundsMono_M33598
public import P.ExistsScaledWeightsWithLogBound_M37621
public import P.InvariantFamilyExtension_M19419
public import P.InverseScaleErrorBounds_M05341
public import P.UniformWeightScaleEstimate_M27595
public import P.ExistsModularParameterThreshold_M64967
public import P.ExistsModularParameterExponent_M40163
public import P.HalfMulLeOne_M77915
public import P.RelationCoordinateEstimate_M38589

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.Filter

def transform_invariant_siegel_family {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    (W : ℕ) [NeZero W] (y : Inv_100 w (∀ α, ZMod (q α))) : Inv_100 w (∀ α, ZMod (q α)) :=
  Inv_100.smul 5 (square_corner_bounds_lift (1 / 5) (fun _ => W) y)

theorem bounded_multiplier_of_cell_bounds (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C c : ℕ,
    ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ) [NeZero N],
    ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : NormalizedWeightCoordinates κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      cartier_image_condition y R' D o → dist_le_of_observable_family_close y S Λ e →
      siegel_scale_bounds sc (fun α : NormalizedWeightCoordinates κ m => (scaled_root_enumeration_certificate η m α.2).concatenate_intervals h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc W ((indexed_root_enumeration_certificate kl linear_approximation_filter m α.2).concatenate_intervals h η), (∀ α, ResidueMomentBounds (ζ α)) →
        Le combine_residue_families_1 y (Inv_100.wei_100 fun α => (ζ α).toInv_100) e₁) →
      cartier_image_condition (transform_invariant_siegel_family W y) (5 * R' + Θ ^ C) (5 * D + sc.T ^ c) (5 * o + sc.T ^ (-(49 / 50 : ℝ))) ∧
      dist_le_of_observable_family_close (transform_invariant_siegel_family W y) (sc.T ^ (1 / 1000 : ℝ)) (5 * Λ + 100) (5 * e) ∧
      siegel_scale_bounds sc (fun α : NormalizedWeightCoordinates κ m => (root_enumeration_certificate_at_scale η m α.2).concatenate_intervals h η) (transform_invariant_siegel_family W y) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
        (5 * δ + neg_mul_error_bound sc 9) ∧
      ∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc W ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) α.2).concatenate_intervals h η), (∀ α, ResidueMomentBounds (ζ α)) →
        Le combine_residue_families_1 (transform_invariant_siegel_family W y) (Inv_100.wei_100 fun α => (ζ α).toInv_100) (5 * e₁ + 5 * e + neg_mul_error_bound sc 9) := by
  obtain ⟨a1, shifted_commutator_sandwich_eq_zero⟩ := FiniteLogWeights.exists_modular_parameter_threshold hH
  obtain ⟨a2, mul_106⟩ := FiniteLogWeights.exists_modular_parameter_exponent hH
  obtain ⟨a3, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := FiniteLogWeights.exists_uniform_modular_parameter_bound hH
  obtain ⟨le_one_sub_inv_mul, scaled_product_le_scaled_sq⟩ := FiniteLogWeights.relation_coordinate_estimate hH
  refine ⟨max (max a1 a2) (max a3 le_one_sub_inv_mul), fun ce hce => ?_⟩
  obtain ⟨C1, c1, t1⟩ := shifted_commutator_sandwich_eq_zero ce (le_trans ((le_max_left _ _).trans (le_max_left _ _)) hce)
  obtain ⟨card_common_zeros_le_of_not_dvd, c2, t2⟩ := mul_106 ce (le_trans ((le_max_right _ _).trans (le_max_left _ _)) hce)
  obtain ⟨vanishing_of_many_curve_points_2, curve_point_vanishing_of_fiber_hypotheses, matrix_submodule_bound_combined⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection ce (le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce)
  obtain ⟨exists_small_kernel_vector_3, integer_ring_criterion_of_saturation, integral_base_of_positive_level⟩ := scaled_product_le_scaled_sq ce (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce)
  refine ⟨max (max C1 card_common_zeros_le_of_not_dvd) (max vanishing_of_many_curve_points_2 exists_small_kernel_vector_3), max (max c1 c2) (max curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation), ?_⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ H W _ h_loc_14161 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
    h_loc_22492 hMod h_loc_20990 h_loc_16413
  exact ⟨t1 _ _ ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _)) B x w sc h η ε Θ m κ kl linear_approximation_filter N R H W h_loc_14161 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h_loc_22492 hMod h_loc_20990 h_loc_16413,
    t2 _ _ ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)) B x w sc h η ε Θ m κ kl linear_approximation_filter N R H W h_loc_14161 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h_loc_22492 hMod h_loc_20990 h_loc_16413,
    matrix_submodule_bound_combined _ _ ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _)) B x w sc h η ε Θ m κ kl linear_approximation_filter N R H W h_loc_14161 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h_loc_22492 hMod h_loc_20990 h_loc_16413,
    integral_base_of_positive_level _ _ ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) B x w sc h η ε Θ m κ kl linear_approximation_filter N R H W h_loc_14161 hW y R' D o U δ e₁ S Λ e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h_loc_22492 hMod h_loc_20990 h_loc_16413⟩

end ExtendedRiemannHypothesis_1.Base
