module

public import P.PairedCoordinateValue_M45825
public import P.GaloisFieldMeasureCondition_M09036
public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.CompareLocalMeasureProfiles_M39698
public import P.EventuallyPlaneIntegralEstimate_M35837

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residue_reindex_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ infinite_place_bounds_1 k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (eval_sum_elim_eq_algebra_map_mul : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q) (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q'),
      E.galois_coordinate_compatibility_1 infinite_place_bounds_1 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses →
    ∀ (r : ℕ) (Θ : ι → galois_weight_type L) (s : ℝ), (∀ b, galois_weight_type.power_series_evaluation_condition E.g m (Θ b)) → (∀ b, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.RelativeDifferentialPointData m r q → E.RelativeDifferentialPointData m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ f : κ → PolynomialListBounds L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → eval_sum_elim_eq_algebra_map_mul k = eval_sum_elim_eq_algebra_map_mul k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      E.S.b (prime_power_fiber_scaling_finset_sum Finset.univ (fun k₁ => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (f k₁)) q (X k₁)) ⊞₂ E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses)
            (E.S.exists_fixed_tripotent_of_idempotent (E.coordinate_correlation eval_sum_elim_eq_algebra_map_mul Θ s X SiegelGeometryCoreHypotheses)) ≤
          ∑ b, (E.A : ℝ) * galois_weight_bound_2 m (Θ b) + s * E.galois_weight_bound_3 κ q + E.g.β * (E.Z ^ k)⁻¹ ∧
        s * E.galois_weight_bound_3 κ q - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) (E.S.exists_fixed_tripotent_of_idempotent (E.coordinate_correlation eval_sum_elim_eq_algebra_map_mul Θ s X SiegelGeometryCoreHypotheses)) := by
  intro infinite_place_bounds_1 k
  obtain ⟨k₁, c₁, h₁⟩ := ExtendedRiemannHypothesis_1.GaloisExtension_6.compare_local_measure_profiles hH infinite_place_bounds_1 k
  obtain ⟨k₂, c₂, h₂⟩ := ExtendedRiemannHypothesis_1.GaloisExtension_6.eventually_plane_integral_estimate hH infinite_place_bounds_1 k
  refine ⟨max k₁ k₂, max c₁ c₂, ?_⟩
  intro E hE ι κ _ _ _ _ eval_sum_elim_eq_algebra_map_mul m q q' _ _ X SiegelGeometryCoreHypotheses hF r Θ s h_mem_1067 h_loc_13445 hS hS' hr hΘ hsA hβ f hf hd
  have hz : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_loc_21051 : ∀ i, i ≤ max k₁ k₂ → ∀ b, E.galois_weight_bound_1 m r (E.Z ^ i)⁻¹ (Θ b) := fun i hi b =>
    BlowupSequenceOpenCover.galois_weight_bound_1.mono le_rfl le_rfl
      (inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hz) _) (pow_le_pow_right₀ hz hi)) (h_loc_13445 b)
  exact ⟨h₁ E (hE.mono (le_max_left _ _)) eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses hF r Θ s h_mem_1067 (h_loc_21051 k₁ (le_max_left _ _)) hS hS' hr hΘ
      hsA hβ f hf hd,
    h₂ E (hE.mono (le_max_right _ _)) eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses hF r Θ s h_mem_1067 (h_loc_21051 k₂ (le_max_right _ _)) hS hS' hr hΘ
      hsA hβ f hf hd⟩

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
