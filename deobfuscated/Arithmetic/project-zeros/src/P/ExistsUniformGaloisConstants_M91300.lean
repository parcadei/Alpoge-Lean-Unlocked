module

public import P.PairedCoordinateValue_M45825
public import P.ExistsCommonSupport_M35108
public import P.NumField_Galois_M75395
public import P.WittCoordinateFamilyEstimate_M59908
public import P.GaloisFieldMeasureCondition_M09036

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_uniform_galois_constants (hH : Quantitative_1.galois_field_measure_condition L) : ∀ infinite_place_bounds_1 k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (eval_sum_elim_eq_algebra_map_mul : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q) (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q'),
      E.galois_coordinate_compatibility_1 infinite_place_bounds_1 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses →
    ∀ f : κ → PolynomialListBounds L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → eval_sum_elim_eq_algebra_map_mul k = eval_sum_elim_eq_algebra_map_mul k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
    ∀ (r N : ℕ), (∀ b V, E.conjugate_index_1 (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => eval_sum_elim_eq_algebra_map_mul k₁ = b), f k₁ τ j) V ≤ r) →
      (r : ℝ) ≤ E.Z ^ 3 → E.RelativeDifferentialPointData m r q' → q' = N * E.P ^ r → N.Coprime E.P →
      matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ (fun k₁ => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (f k₁)) q (X k₁)) ⊞₂ E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) (E.coordinate_family_value eval_sum_elim_eq_algebra_map_mul N X SiegelGeometryCoreHypotheses) ≤
        E.galois_weight_bound_3 κ q + (E.Z ^ k)⁻¹ := by
  intro infinite_place_bounds_1 k
  obtain ⟨c₁, h₁⟩ := ExtendedRiemannHypothesis_1.GaloisMeasure.exists_common_support hH infinite_place_bounds_1 (k + infinite_place_bounds_1 + 1)
  obtain ⟨c₂, h₂⟩ := ExtendedRiemannHypothesis_1.GaloisMeasure.split hH infinite_place_bounds_1 (k + 1)
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι κ _ _ _ _ eval_sum_elim_eq_algebra_map_mul m q q' _ _ X SiegelGeometryCoreHypotheses hF f hf hd r N ht hr hS hq hN
  have hM := h₁ E (hE.mono (le_max_left _ _)) eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses hF f hf hd
  have hSp := h₂ E (hE.mono (le_max_right _ _)) eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses hF f hf hd r N ht hr hS hq hN
  have hn := ExtendedRiemannHypothesis_1.GaloisMeasure.witt_coordinate_family_estimate E eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses infinite_place_bounds_1 hF r N hq
  have hz : (0 : ℝ) < E.Z := by linarith [E.number_field_measure_eq]
  have hz3 : (3 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
  have hlip := pairing_sub_profile_bound (E.coordinate_family_value eval_sum_elim_eq_algebra_map_mul N X SiegelGeometryCoreHypotheses)
    (prime_power_fiber_scaling_finset_sum Finset.univ (fun k₁ => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (f k₁)) q (X k₁)) ⊞₂ E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses)
    (E.coordinate_average eval_sum_elim_eq_algebra_map_mul f q' SiegelGeometryCoreHypotheses ⊞₂ E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses)
  rw [matrix_family_pairing_comm (E.coordinate_family_value eval_sum_elim_eq_algebra_map_mul N X SiegelGeometryCoreHypotheses), matrix_family_pairing_comm (E.coordinate_family_value eval_sum_elim_eq_algebra_map_mul N X SiegelGeometryCoreHypotheses)] at hlip
  have hpk : (0 : ℝ) < E.Z ^ infinite_place_bounds_1 := pow_pos hz _
  have e1 : E.Z ^ infinite_place_bounds_1 * (E.Z ^ (k + infinite_place_bounds_1 + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + infinite_place_bounds_1 + 1 = (k + 1) + infinite_place_bounds_1 by ring, pow_add]
    field_simp
  have e2 : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h3 : 3 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hz]; exact hz3
    rw [pow_succ, mul_inv]
    have hk : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg hz.le _)
    nlinarith
  have height_bound_prod : isi_100 (E.coordinate_family_value eval_sum_elim_eq_algebra_map_mul N X SiegelGeometryCoreHypotheses) *
      dist (prime_power_fiber_scaling_finset_sum Finset.univ (fun k₁ => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (f k₁)) q (X k₁)) ⊞₂ E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses)
        (E.coordinate_average eval_sum_elim_eq_algebra_map_mul f q' SiegelGeometryCoreHypotheses ⊞₂ E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) ≤ 2 * (E.Z ^ (k + 1))⁻¹ := by
    calc _ ≤ (2 * E.Z ^ infinite_place_bounds_1) * (E.Z ^ (k + infinite_place_bounds_1 + 1))⁻¹ :=
          mul_le_mul hn hM dist_nonneg (by positivity)
      _ = 2 * (E.Z ^ (k + 1))⁻¹ := by rw [mul_assoc, e1]
  have := (abs_le.1 hlip).2
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
