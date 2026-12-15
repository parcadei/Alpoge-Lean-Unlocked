module

public import P.PairedCoordinateValue_M45825
public import P.GaloisFieldMeasureCondition_M09036
public import P.ResidueErrorProjectionEq_M58109
public import P.UniformPairBoundedComparison_M62826
public import P.AffineChartOfStalkCondition_M45251
public import P.SkewPairingOfTendsto_M34679
public import P.DistFixedTripotentLe_M14136

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_reindexed_coordinate_bound (hH : Quantitative_1.galois_field_measure_condition L) : ∀ infinite_place_bounds_1 k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (eval_sum_elim_eq_algebra_map_mul : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → characteristic_locus → mem_of_coordinate_extension E.w.D q) (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q'),
      E.galois_coordinate_compatibility_1 infinite_place_bounds_1 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses →
    ∀ (r : ℕ) (Θ : ι → galois_weight_type L) (s : ℝ), (∀ b, galois_weight_type.power_series_evaluation_condition E.g m (Θ b)) → (∀ b, E.galois_weight_bound_1 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.RelativeDifferentialPointData m r q → E.RelativeDifferentialPointData m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ (a : galois_weight_type L) (k₁ : κ), E.EncodingSizeBounds m a q →
      E.S.b (E.ℛ.pow_100 a q (X k₁)) (E.S.exists_fixed_tripotent_of_idempotent (E.A • E.ℛ.pow_100 (Θ (eval_sum_elim_eq_algebra_map_mul k₁)) q (X k₁))) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.pow_100 a q (X k₁)) (E.S.exists_fixed_tripotent_of_idempotent (E.coordinate_correlation eval_sum_elim_eq_algebra_map_mul Θ s X SiegelGeometryCoreHypotheses)) := by
  intro infinite_place_bounds_1 k
  obtain ⟨exists_bounded_integer_kernel_generators, cr, hr⟩ := rare_residue_pairing_bound (L := L) (infinite_place_bounds_1 + 2) (k + 1)
  obtain ⟨pairing_eq_zero_of_weight_sum_ne_zero_1, co, ho⟩ := ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.GaloisFamilies.ske_100 hH infinite_place_bounds_1 (exists_bounded_integer_kernel_generators + k + 3)
  obtain ⟨cs, hs⟩ := ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.GaloisFamilies.affine_chart_of_stalk_condition (L := L) infinite_place_bounds_1
  obtain ⟨cm, hm⟩ := ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.move (L := L) infinite_place_bounds_1
  refine ⟨pairing_eq_zero_of_weight_sum_ne_zero_1, max (max cr co) (max cs cm) + infinite_place_bounds_1 + k + 10, ?_⟩
  intro E hE ι κ _ _ _ _ eval_sum_elim_eq_algebra_map_mul m q q' _ _ X SiegelGeometryCoreHypotheses hF r Θ s h_mem_1067 h_loc_13445 h_loc_16225 h_arg_13565 hlo_128 h_loc_12586 hsA h_loc_19268 a k₁ h_loc_15316
  have hM1 : cr ≤ max (max cr co) (max cs cm) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM2 : co ≤ max (max cr co) (max cs cm) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM3 : cs ≤ max (max cr co) (max cs cm) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_le_5598 : cm ≤ max (max cr co) (max cs cm) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hy0, h_loc_7254, hu0, h_loc_23147, hw0, hwn⟩ :=
    hs E (hE.mono (by omega)) eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses hF Θ s h_mem_1067 hsA a k₁ h_loc_15316
  obtain ⟨h_loc_20135, h_loc_24610⟩ :=
    ho E (hE.mono (by omega)) eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses hF r Θ s h_mem_1067 h_loc_13445 h_loc_16225 h_arg_13565 hlo_128 hsA h_loc_19268 a k₁ h_loc_15316
  have h_cont_63 := hm E (hE.mono (by omega)) eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses hF Θ s h_mem_1067 h_loc_12586 hsA h_loc_19268 k₁
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos map_zeta_ratio
  have hZne : E.Z ≠ 0 := h_diff.ne'
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos pol_110
  have h_ne_zero_1056 : 0 ≤ E.g.β := le_trans (pow_nonneg adj_101.le _) E.log_terms_le_fractional_powers.1.2.2.2.1
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [BlowupSequenceOpenCover.A, Real.coe_toNNReal _ (mul_nonneg h_ne_zero_1056 h_diff.le)]
  have h_loc_16442 : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 (Θ (eval_sum_elim_eq_algebra_map_mul k₁)) q (X k₁)))
        (E.S.dist_le_of_rare_residue_error (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) ⊞₂
          (s / E.A).toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses)) -
      matrix_family_bilinear_form (E.ℛ.pow_100 (Θ (eval_sum_elim_eq_algebra_map_mul k₁)) q (X k₁))
        (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) ⊞₂
          (s / E.A).toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) ≤ (E.Z ^ exists_bounded_integer_kernel_generators)⁻¹ :=
    h_loc_20135.trans (inv_anti₀ (pow_pos h_diff _) (pow_le_pow_right₀ map_zeta_ratio (by omega)))
  have h_mem_2089 := hr E (hE.mono (by omega)) _ _ _ hy0 hu0 hw0 h_loc_7254 h_loc_23147 hwn h_loc_16442
  have hlip := E.S.exists_alg_closed_valuation_extension.lipschitz_difference_bound (E.ℛ.pow_100 a q (X k₁))
    (com_125.Field.Quantitative_1.GaloisNumberField.chart_density_eq_zero E.S.exists_alg_closed_valuation_extension (E.coordinate_correlation eval_sum_elim_eq_algebra_map_mul Θ s X SiegelGeometryCoreHypotheses))
    (com_125.Field.Quantitative_1.GaloisNumberField.chart_density_eq_zero E.S.exists_alg_closed_valuation_extension (E.A • (E.ℛ.pow_100 (Θ (eval_sum_elim_eq_algebra_map_mul k₁)) q (X k₁) ⊞₂
          (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) ⊞₂
            (s / E.A).toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses))))
  have hdist := (com_125.Field.Quantitative_1.GaloisNumberField.dist_fixed_tripotent_le E.S.exists_alg_closed_valuation_extension _ _).trans h_cont_63
  have hL := mul_le_mul (mul_le_mul_of_nonneg_left h_loc_7254 (by norm_num : (0 : ℝ) ≤ 2)) hdist dist_nonneg
    (by positivity)
  have h_loc_1985 := mul_le_mul_of_nonneg_left h_loc_24610 E.A.coe_nonneg
  rw [mul_neg] at h_loc_1985
  have h_loc_5685 : E.Z⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) E.number_field_measure_eq
  have integral_linear_independence : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg h_diff.le _)
  have number_field_polynomial_4 : E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 100 := by
    rw [pow_succ, mul_inv]
    calc E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ E.g.β * ((E.Z ^ k)⁻¹ * (100 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_loc_5685 integral_linear_independence) h_ne_zero_1056
      _ = E.g.β * (E.Z ^ k)⁻¹ / 100 := by ring
  have eighth_power_derivation_identity : E.Z * (E.Z ^ (k + 1 + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [pow_succ E.Z (k + 1), mul_inv, mul_left_comm, mul_inv_cancel₀ hZne, mul_one]
  have double_block_equiv_1 : (E.A : ℝ) * (E.Z ^ (exists_bounded_integer_kernel_generators + k + 3))⁻¹ ≤ E.g.β * (E.Z ^ k)⁻¹ / 100 := by
    calc (E.A : ℝ) * (E.Z ^ (exists_bounded_integer_kernel_generators + k + 3))⁻¹ ≤ (E.A : ℝ) * (E.Z ^ (k + 1 + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos h_diff _) (pow_le_pow_right₀ map_zeta_ratio (by omega)))
            E.A.coe_nonneg
      _ = E.g.β * (E.Z * (E.Z ^ (k + 1 + 1))⁻¹) := by rw [hA]; ring
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by rw [eighth_power_derivation_identity]
      _ ≤ _ := number_field_polynomial_4
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.ramification_index_pos.le (sq_nonneg _)
  have hZT : E.Z ^ (infinite_place_bounds_1 + 2) * E.Z * E.Z ^ k ≤ E.sc.T := by
    calc E.Z ^ (infinite_place_bounds_1 + 2) * E.Z * E.Z ^ k = E.Z ^ (infinite_place_bounds_1 + k + 3) := by ring
      _ ≤ E.Z ^ (max (max cr co) (max cs cm) + infinite_place_bounds_1 + k + 10) := pow_le_pow_right₀ map_zeta_ratio (by omega)
      _ ≤ E.sc.T := hE.2.1
  have h_ne_zero_1243 : (E.sc.T ^ E.nat_matrix_to_real)⁻¹ ≤ (E.sc.T ^ 10)⁻¹ :=
    inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 (by have := hE.1; omega))
  have h_loc_20349 : E.sc.T ^ 3 * (E.sc.T ^ 10)⁻¹ = (E.sc.T ^ 7)⁻¹ := by
    rw [show E.sc.T ^ 10 = E.sc.T ^ 3 * E.sc.T ^ 7 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ adj_101.ne'), one_mul]
  have h_loc_6344 : E.sc.T ^ 3 * E.sc.e ≤ (E.sc.T ^ 7)⁻¹ := by
    rw [← h_loc_20349]
    exact mul_le_mul_of_nonneg_left (E.log_terms_le_fractional_powers.1.1.1.trans h_ne_zero_1243) (pow_nonneg adj_101.le _)
  have h7 : (E.sc.T ^ 7)⁻¹ ≤ (100 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (le_trans E.sc.hundred_le_thirtieth_power (le_self_pow₀ pol_110 (by norm_num)))
  have abv_100 : 6 * E.Z ^ (infinite_place_bounds_1 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k ≤ (2 : ℝ)⁻¹ := by
    calc 6 * E.Z ^ (infinite_place_bounds_1 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k =
          6 * (E.Z ^ (infinite_place_bounds_1 + 2) * E.Z * E.Z ^ k) * (E.sc.e * E.sc.T ^ 2) := by ring
      _ ≤ 6 * E.sc.T * (E.sc.e * E.sc.T ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZT (by norm_num)) he0
      _ = 6 * (E.sc.T ^ 3 * E.sc.e) := by ring
      _ ≤ 6 * (100 : ℝ)⁻¹ := by linarith
      _ ≤ (2 : ℝ)⁻¹ := by norm_num
  have hX : 6 * E.Z ^ (infinite_place_bounds_1 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) ≤ (2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹ := by
    calc 6 * E.Z ^ (infinite_place_bounds_1 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) =
          6 * E.Z ^ (infinite_place_bounds_1 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2) * E.Z ^ k * (E.Z ^ k)⁻¹ :=
          (mul_inv_cancel_right₀ (pow_ne_zero _ hZne) _).symm
      _ ≤ (2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right abv_100 integral_linear_independence
  have specialize_rename_eq_aeval : 2 * E.Z ^ (infinite_place_bounds_1 + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    calc 2 * E.Z ^ (infinite_place_bounds_1 + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) =
          E.g.β * (6 * E.Z ^ (infinite_place_bounds_1 + 2) * E.Z * (E.sc.e * E.sc.T ^ 2)) := by rw [hA]; ring
      _ ≤ E.g.β * ((2 : ℝ)⁻¹ * (E.Z ^ k)⁻¹) := mul_le_mul_of_nonneg_left hX h_ne_zero_1056
      _ = E.g.β * (E.Z ^ k)⁻¹ / 2 := by ring
  have h_loc_19254 : E.S.b (E.ℛ.pow_100 a q (X k₁)) (E.S.exists_fixed_tripotent_of_idempotent (E.A • (E.ℛ.pow_100 (Θ (eval_sum_elim_eq_algebra_map_mul k₁)) q (X k₁) ⊞₂
          (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) ⊞₂
            (s / E.A).toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses)))) -
      2 * E.Z ^ (infinite_place_bounds_1 + 2) * (3 * (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤
      E.S.b (E.ℛ.pow_100 a q (X k₁)) (E.S.exists_fixed_tripotent_of_idempotent (E.coordinate_correlation eval_sum_elim_eq_algebra_map_mul Θ s X SiegelGeometryCoreHypotheses)) := by
    have h1 := (abs_le.mp hlip).1
    have h2 := hL
    linarith
  have h_loc_20012 : E.S.b (E.ℛ.pow_100 a q (X k₁)) (E.S.exists_fixed_tripotent_of_idempotent (E.A • E.ℛ.pow_100 (Θ (eval_sum_elim_eq_algebra_map_mul k₁)) q (X k₁))) -
      (E.A : ℝ) * (E.Z ^ (exists_bounded_integer_kernel_generators + k + 3))⁻¹ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤
      E.S.b (E.ℛ.pow_100 a q (X k₁)) (E.S.exists_fixed_tripotent_of_idempotent (E.A • (E.ℛ.pow_100 (Θ (eval_sum_elim_eq_algebra_map_mul k₁)) q (X k₁) ⊞₂
          (prime_power_fiber_scaling_finset_sum (Finset.univ.filter fun b => b ≠ eval_sum_elim_eq_algebra_map_mul k₁) (fun b => E.ℛ.pow_100 (Θ b) q' (SiegelGeometryCoreHypotheses b)) ⊞₂
            (s / E.A).toNNReal • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses)))) := by
    linarith
  have hnn : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg h_ne_zero_1056 integral_linear_independence
  linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
