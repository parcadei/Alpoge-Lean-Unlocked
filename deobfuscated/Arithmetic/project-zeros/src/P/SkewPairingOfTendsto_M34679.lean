module

public import P.PairedCoordinateValue_M45825
public import P.GaloisFieldMeasureCondition_M09036
public import P.ExistsAuxiliaryPolynomialBound_M91244
public import P.ExistsWittAffineRelationConstants_M75862

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.GaloisFamilies

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ske_100 (hH : Quantitative_1.galois_field_measure_condition L) : ∀ infinite_place_bounds_1 k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (eval_sum_elim_eq_algebra_map_mul : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q) (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q'),
      E.galois_coordinate_compatibility_1 infinite_place_bounds_1 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses →
    ∀ (r : ℕ) (Θ : ι → galois_weight_type L) (s : ℝ), (∀ b, galois_weight_type.power_series_evaluation_condition E.g m (Θ b)) → (∀ b, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.RelativeDifferentialPointData m r q → E.RelativeDifferentialPointData m r q' → (r : ℝ) ≤ E.Z ^ 3 → s ≤ E.A → E.g.β ≤ s →
    ∀ (a : galois_weight_type L) (k₁ : κ), E.EncodingSizeBounds m a q →
      matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 (Θ (eval_sum_elim_eq_algebra_map_mul k₁)) q (X k₁))) (E.S.dist_le_of_rare_residue_error (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) ⊞₂
               (s / E.A).toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses)) -
               matrix_family_bilinear_form (E.ℛ.pow_100 (Θ (eval_sum_elim_eq_algebra_map_mul k₁)) q (X k₁)) (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) ⊞₂
               (s / E.A).toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) ≤ (E.Z ^ k)⁻¹ ∧
      -(E.Z ^ k)⁻¹ ≤ matrix_family_bilinear_form (E.ℛ.pow_100 a q (X k₁)) (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) ⊞₂
          (s / E.A).toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) := by
  intro infinite_place_bounds_1 k
  obtain ⟨k', cr, hr⟩ := GaloisMeasure_8.exists_witt_affine_relation_constants (L := L) infinite_place_bounds_1 (k + 1)
  obtain ⟨cl, hl⟩ := GaloisMeasure_8.exists_auxiliary_polynomial_bound (L := L) infinite_place_bounds_1
  refine ⟨k', max cr cl + k + 10, ?_⟩
  intro E hE ι κ _ _ _ _ eval_sum_elim_eq_algebra_map_mul m q q' _ _ X SiegelGeometryCoreHypotheses hF r Θ s h_mem_1067 h_loc_13445 h_loc_16225 h_arg_13565 hlo_128 hsA h_loc_19268 a k₁ h_loc_15316
  have h_loc_16502 : cr ≤ max cr cl + k + 10 := by omega
  have nonvanishing_on_closed_ball_of_frequently : cl ≤ max cr cl + k + 10 := by omega
  have h_loc_7287 : E.EncodingSizeBounds m (Θ (eval_sum_elim_eq_algebra_map_mul k₁)) q := ⟨h_loc_15316.1, h_loc_15316.2.1, h_loc_15316.2.2.1, h_mem_1067 _, h_loc_15316.2.2.2.2⟩
  have h1 := hr E (hE.mono h_loc_16502) eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses hF r Θ s h_mem_1067 h_loc_13445 h_loc_16225 h_arg_13565 hlo_128 hsA h_loc_19268 k₁
  have h2 := hl E (hE.mono nonvanishing_on_closed_ball_of_frequently) eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses hF Θ s h_mem_1067 hsA h_loc_19268 (Θ (eval_sum_elim_eq_algebra_map_mul k₁)) k₁ h_loc_7287
  have h3 := hl E (hE.mono nonvanishing_on_closed_ball_of_frequently) eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses hF Θ s h_mem_1067 hsA h_loc_19268 a k₁ h_loc_15316
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos map_zeta_ratio
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos pol_110
  have combined_bound_eq : (E.sc.T ^ E.nat_matrix_to_real)⁻¹ ≤ (E.sc.T ^ 3)⁻¹ :=
    inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 (by have := hE.1; omega))
  have he : E.sc.e * E.sc.T ^ 2 ≤ E.sc.T⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (E.log_terms_le_fractional_powers.1.1.1.trans combined_bound_eq) (sq_nonneg _)
      _ = E.sc.T⁻¹ := by
          rw [show E.sc.T ^ 3 = E.sc.T ^ 2 * E.sc.T by ring, mul_inv, mul_comm, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero _ adj_101.ne'), one_mul]
  have h_le_5885 : E.sc.T⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ :=
    inv_anti₀ (pow_pos h_diff _) ((pow_le_pow_right₀ map_zeta_ratio (by omega : k + 1 ≤ max cr cl + k + 10)).trans hE.2.1)
  have integral_linear_independence : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg h_diff.le _)
  have h_le_6810 : 0 ≤ (E.Z ^ (k + 1))⁻¹ := inv_nonneg.2 (pow_nonneg h_diff.le _)
  have hsum : (E.Z ^ (k + 1))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h_loc_5685 : E.Z⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (le_trans (by norm_num) E.number_field_measure_eq)
    have h := mul_le_mul_of_nonneg_left h_loc_5685 integral_linear_independence
    rw [pow_succ, mul_inv]
    linarith
  constructor
  · linarith
  · linarith

end ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.GaloisFamilies

end
