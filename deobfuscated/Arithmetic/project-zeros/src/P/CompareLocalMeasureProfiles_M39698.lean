module
public import P.PairedCoordinateValue_M45825
public import P.GaloisFieldMeasureCondition_M09036
public import P.ExistsCommonSupport_M35108
public import P.LiftChangeIndex_M20150
public import P.ResidueErrorProjectionEq_M58109
public import P.ExistsWittCoordinateBounds_M06469
public import P.EncodingBoundsOfSmallRange_M23469
public import P.AffineChartOfStalkCondition_M69902
public import P.DistFixedTripotentLe_M14136

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisExtension_6

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem disjoint_fiber_sum_apply {ι κ : Type} [Fintype κ] [DecidableEq ι] (eval_sum_elim_eq_algebra_map_mul : κ → ι) (f : κ → PolynomialListBounds L) (m : ℕ)
    (hf : ∀ k τ j, f k τ j ≤ m)
    (hd : ∀ k k', k ≠ k' → eval_sum_elim_eq_algebra_map_mul k = eval_sum_elim_eq_algebra_map_mul k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) (b : ι) (τ) (j) :
    BlowupSequenceOpenCover.fiber_polynomial_bounds eval_sum_elim_eq_algebra_map_mul f b τ j ≤ m := by
  unfold BlowupSequenceOpenCover.fiber_polynomial_bounds
  by_cases h : ∃ k₀ ∈ Finset.univ.filter (fun k => eval_sum_elim_eq_algebra_map_mul k = b), f k₀ τ j ≠ 0
  · obtain ⟨k₀, hk₀, eva_108⟩ := h
    rw [Finset.sum_eq_single_of_mem k₀ hk₀ (fun k hk h_le_515 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hk₀
      exact hd k₀ k (Ne.symm h_le_515) (hk₀.trans hk.symm) τ j eva_108)]
    exact hf k₀ τ j
  · push_neg at h
    rw [Finset.sum_eq_zero h]
    exact Nat.zero_le _

theorem compare_local_measure_profiles (hH : Quantitative_1.galois_field_measure_condition L) : ∀ infinite_place_bounds_1 k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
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
          ∑ b, (E.A : ℝ) * galois_weight_bound_2 m (Θ b) + s * E.galois_weight_bound_3 κ q + E.g.β * (E.Z ^ k)⁻¹ := by
  intro infinite_place_bounds_1 k
  obtain ⟨c₁, h₁⟩ := ExtendedRiemannHypothesis_1.GaloisMeasure.exists_common_support hH infinite_place_bounds_1 (k + infinite_place_bounds_1 + 5)
  obtain ⟨eventually_one_le_weighted_norm_sq, hu⟩ := residue_error_triangle_bound (L := L) (infinite_place_bounds_1 + 2) (k + 2)
  obtain ⟨km, cm, hm⟩ := exists_witt_coordinate_bounds (L := L) infinite_place_bounds_1 (k + 3)
  obtain ⟨cs, h_loc_20222⟩ := ExtendedRiemannHypothesis_1.GaloisExtension_6.GaloisConjugate.affine_chart_of_stalk_condition (L := L) infinite_place_bounds_1
  refine ⟨km, max (max c₁ eventually_one_le_weighted_norm_sq) (max cm cs), ?_⟩
  intro E hE ι κ _ _ _ _ eval_sum_elim_eq_algebra_map_mul m q q' _ _ X SiegelGeometryCoreHypotheses hF r Θ s h_mem_1067 h_loc_13445 hS hS' hr hΘ hsA hβ f hf hd
  have h_loc_9427 := hE.mono (le_trans (le_max_left c₁ eventually_one_le_weighted_norm_sq) (le_max_left _ _))
  have h_loc_22855 := hE.mono (le_trans (le_max_right c₁ eventually_one_le_weighted_norm_sq) (le_max_left _ _))
  have h_loc_3361 := hE.mono (le_trans (le_max_left cm cs) (le_max_right _ _))
  have h_mem_2178 := hE.mono (le_trans (le_max_right cm cs) (le_max_right _ _))
  have h_loc_20912 := (ExtendedRiemannHypothesis_1.NumberFieldGaloisActions.lift_change_index E eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses infinite_place_bounds_1 hF).1
  obtain ⟨hm1, h_loc_17113, -, h_le_7038, -, h_arg_1943, -, -, h_loc_21404, -, -, h_le_4702⟩ := id hF
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos map_zeta_ratio
  have h_ne_zero_1056 : 0 < E.g.β := E.g.beta_condition
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [BlowupSequenceOpenCover.A, Real.coe_toNNReal _ (mul_nonneg h_ne_zero_1056.le h_diff.le)]
  have h_ne_zero_861 : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hs0 : 0 ≤ s := h_ne_zero_1056.le.trans hβ
  set s' : ℝ≥0 := (s / E.A).toNNReal with h_arg_12700
  have h_le_4980 : s' ≤ 1 := by
    rw [h_arg_12700, Real.toNNReal_le_one]
    exact (div_le_one h_ne_zero_861).2 hsA
  have h_loc_4532 : (E.A : ℝ) * (s' : ℝ) = s := by
    rw [h_arg_12700, Real.coe_toNNReal _ (div_nonneg hs0 h_ne_zero_861.le)]
    field_simp
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_loc_17113.trans E.scale_identity
  have h_loc_11788 := disjoint_fiber_sum_apply eval_sum_elim_eq_algebra_map_mul f m hf hd
  obtain ⟨h_mem_1528, h_loc_13118, hu0, h_loc_23147⟩ := h_loc_20222 E h_mem_2178 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses hF Θ s' h_mem_1067 h_le_4980 f h_loc_11788
  have hU : E.coordinate_correlation eval_sum_elim_eq_algebra_map_mul Θ s X SiegelGeometryCoreHypotheses = E.A • (E.residue_family_element Θ (fun _ => q') SiegelGeometryCoreHypotheses ⊞₂ s' • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses) := by
    have hc : E.A * s' = s.toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, h_loc_4532, Real.coe_toNNReal _ hs0]
    rw [BlowupSequenceOpenCover.coordinate_correlation, BlowupSequenceOpenCover.residue_family_element, MetricCone.smul_metric_cone_box, com_125.smul_finset_sum_character, smul_smul, hc]
  rw [hU]
  set Y := prime_power_fiber_scaling_finset_sum Finset.univ (fun k₁ => E.ℛ.pow_100 (E.exists_multiple_of_eigenvalue_mem (f k₁)) q (X k₁)) ⊞₂ E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses with h_loc_21456
  set Y' := E.coordinate_average eval_sum_elim_eq_algebra_map_mul f q' SiegelGeometryCoreHypotheses ⊞₂ E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses with h_arg_11979
  set u' := E.residue_family_element Θ (fun _ => q') SiegelGeometryCoreHypotheses ⊞₂ s' • E.paired_coordinate_value_2 eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses with h_arg_13884
  have hM : dist Y Y' ≤ (E.Z ^ (k + infinite_place_bounds_1 + 5))⁻¹ := h₁ E h_loc_9427 eval_sum_elim_eq_algebra_map_mul m q q' X SiegelGeometryCoreHypotheses hF f hf hd
  have hlip := E.S.exists_alg_closed_valuation_extension.boundary_difference_distance_bound Y Y' (com_125.Field.Quantitative_1.GaloisNumberField.chart_density_eq_zero E.S.exists_alg_closed_valuation_extension (E.A • u'))
  have h_loc_19254 : E.S.b Y (E.S.exists_fixed_tripotent_of_idempotent (E.A • u')) - E.S.b Y' (E.S.exists_fixed_tripotent_of_idempotent (E.A • u')) ≤
      2 * dist Y Y' * dist (E.S.exists_fixed_tripotent_of_idempotent (E.A • u')) ProjectiveKobayashiChain.o := (abs_le.mp hlip).2
  have h_loc_21451 : (E.A • u').mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [Mri_100.residue_weight_eq_succ, hu0, mul_zero]
  have hno : dist (E.S.exists_fixed_tripotent_of_idempotent (E.A • u')) ProjectiveKobayashiChain.o = E.A * isi_100 u' := by
    have h := E.S.exists_alg_closed_valuation_extension.dist_basepoint_eq_filtration_value (E.A • u')
    rw [normalize_eq_self_of_zero h_loc_21451, MetricCone.gauss_valuation_smul] at h
    exact h
  have height_linear_forms_le : E.S.b Y' (E.S.exists_fixed_tripotent_of_idempotent (E.A • u')) ≤ E.A * matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error Y') (E.S.dist_le_of_rare_residue_error u') + E.g.β * (E.Z ^ (k + 2))⁻¹ :=
    hu E h_loc_22855 Y' u' h_mem_1528 hu0 h_loc_13118
  have hΓ : Real.log (Fintype.card (κ → mem_of_coordinate_extension E.w.D q)) = E.galois_weight_bound_3 κ q := by
    rw [BlowupSequenceOpenCover.galois_weight_bound_3, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have h_loc_9215 : ∀ b, E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.fiber_polynomial_bounds eval_sum_elim_eq_algebra_map_mul f b)) q' := fun b =>
    encoding_bounds_of_small_range (E := E) (BlowupSequenceOpenCover.fiber_polynomial_bounds eval_sum_elim_eq_algebra_map_mul f b) (h_loc_11788 b) hm1 hmn h_loc_17113 h_loc_21404
  have h_loc_1003 : ∀ b, E.EncodingSizeBounds m (Θ b) q' := fun b => ⟨hm1, hmn, h_loc_17113, h_mem_1067 b, h_loc_21404⟩
  have h_le_7446 : Real.log (Fintype.card (κ → mem_of_coordinate_extension E.w.D q)) ≤ E.Z ^ infinite_place_bounds_1 := by rw [hΓ]; exact h_arg_1943
  have hmono : matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error Y') (E.S.dist_le_of_rare_residue_error u') ≤
      ∑ b, galois_weight_bound_2 m (Θ b) + (s' : ℝ) * E.galois_weight_bound_3 κ q + (E.Z ^ (k + 3))⁻¹ := by
    rw [← hΓ]
    exact hm E h_loc_3361 m r (fun b => E.exists_multiple_of_eigenvalue_mem (BlowupSequenceOpenCover.fiber_polynomial_bounds eval_sum_elim_eq_algebra_map_mul f b)) Θ (fun _ => q') SiegelGeometryCoreHypotheses
      (fun o k => E.combine_reindexed_coordinate_families eval_sum_elim_eq_algebra_map_mul X SiegelGeometryCoreHypotheses k o) s' h_le_7038 hr h_le_7446 h_le_4980 h_loc_9215 h_loc_1003 h_loc_13445 (fun _ => hS')
      (fun _ => h_le_4702) h_loc_20912
  have integral_linear_independence : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg h_diff.le _)
  have hZne : E.Z ≠ 0 := h_diff.ne'
  have e1 : E.Z ^ (infinite_place_bounds_1 + 2) * E.Z * (E.Z ^ (k + infinite_place_bounds_1 + 5))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + infinite_place_bounds_1 + 5 = (k + 2) + (infinite_place_bounds_1 + 2) + 1 by ring, pow_add, pow_add, pow_one]
    field_simp <;> ring
  have e2 : E.Z * (E.Z ^ (k + 3))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + 3 = (k + 2) + 1 by ring, pow_succ]
    field_simp <;> ring
  have spe_100 : 4 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hZ2 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith [E.number_field_measure_eq]
    rw [pow_add, mul_inv]
    calc 4 * ((E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹) = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 2)⁻¹) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := by
        apply mul_le_mul_of_nonneg_left _ integral_linear_independence
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact hZ2
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have h_loc_6260 : dist (E.S.exists_fixed_tripotent_of_idempotent (E.A • u')) ProjectiveKobayashiChain.o ≤ E.A * E.Z ^ (infinite_place_bounds_1 + 2) := by
    rw [hno]
    exact mul_le_mul_of_nonneg_left h_loc_23147 h_ne_zero_861.le
  have height_bound_prod : 2 * dist Y Y' * dist (E.S.exists_fixed_tripotent_of_idempotent (E.A • u')) ProjectiveKobayashiChain.o ≤ 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) := by
    have h := mul_le_mul hM h_loc_6260 dist_nonneg (inv_nonneg.2 (pow_nonneg h_diff.le _))
    have h' : (E.Z ^ (k + infinite_place_bounds_1 + 5))⁻¹ * (E.A * E.Z ^ (infinite_place_bounds_1 + 2)) = E.g.β * (E.Z ^ (k + 2))⁻¹ := by
      rw [hA, ← e1]
      ring
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans h'.le) (by norm_num)
  have h_loc_17485 : (E.A : ℝ) * matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error Y') (E.S.dist_le_of_rare_residue_error u') ≤
      ∑ b, (E.A : ℝ) * galois_weight_bound_2 m (Θ b) + s * E.galois_weight_bound_3 κ q + E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    calc (E.A : ℝ) * matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error Y') (E.S.dist_le_of_rare_residue_error u') ≤
          (E.A : ℝ) * (∑ b, galois_weight_bound_2 m (Θ b) + (s' : ℝ) * E.galois_weight_bound_3 κ q + (E.Z ^ (k + 3))⁻¹) :=
          mul_le_mul_of_nonneg_left hmono h_ne_zero_861.le
      _ = ∑ b, (E.A : ℝ) * galois_weight_bound_2 m (Θ b) + ((E.A : ℝ) * (s' : ℝ)) * E.galois_weight_bound_3 κ q +
          E.g.β * (E.Z * (E.Z ^ (k + 3))⁻¹) := by
          rw [mul_add, mul_add, Finset.mul_sum, hA]
          ring
      _ = _ := by rw [h_loc_4532, e2]
  have h4 : 4 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc 4 * (E.g.β * (E.Z ^ (k + 2))⁻¹) = E.g.β * (4 * (E.Z ^ (k + 2))⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left spe_100 h_ne_zero_1056.le
  linarith [h_loc_19254, height_bound_prod, height_linear_forms_le, h_loc_17485, h4]

end ExtendedRiemannHypothesis_1.GaloisExtension_6

end
