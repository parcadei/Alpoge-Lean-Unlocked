module

public import P.LargeScaleUniformEstimate_M53687
public import P.ResidueCancellationEstimate_M24607
public import P.ProductBoxFamily_M54296

public import P.Measure_ZMod_M67358
public import P.UniformEntropyEqSumLog_M64007
public import P.UltrascaleFamilyWeightBound_M19526
public import P.AlgebraicEvalEvalHeightBound_M49071
public import P.LeSqrtMulRpowOfSqLe_M90103
public import P.Measure_NNReal_M79177
public import P.NormLeAddMulOfLe_M47371

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.matrix_measure_condition

set_option maxHeartbeats 800000 in
theorem exists_scale_threshold_with_parameter (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (PrimeToLevelData : ℝ), 2 ≤ PrimeToLevelData → multiplicity_scale_condition e N 1 PrimeToLevelData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : weighted_atlas_transform.Data_1 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = gal_200 (ν u)) → (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = weighted_atlas_transform.filtration_eq_self_of_bounded R (σ' • (product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z))) →
      D.g (Fin.last k) = weighted_atlas_transform.projective_point_matrix OnePoint.infty →
      D.z (Fin.last k) = weighted_atlas_transform.filtration_eq_self_of_bounded R (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z) ⊞₂
        hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B')) →
      k * σ' * stage_measure_bound sc.n st + hi * aggregate_statistic e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤
        matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o))) := by
  obtain ⟨coordinate_field_const, hP⟩ := PrimeResidueFamily.galois_prime_family_reduction hS (c₁ + 8)
  obtain ⟨cS, h_loc_10887⟩ := ResidueDensity_1.swap hS (c₁ + 8)
  obtain ⟨cN, hN⟩ := IntegrableBound.exists_uniform_scale_threshold hS
  obtain ⟨isa_101, hA⟩ := NonnegativeMeasureBounds_2.exists_modular_scale_threshold hS (c₁ + 8)
  refine ⟨coordinate_field_const + cS + cN + isa_101 + 3 * c₁ + 1000, ?_⟩
  intro c hc w sc g h_le_8075 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hsupp hhi hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ h_loc_10017
    h_arg_12993 J k ν hν prime_measure_eq_4 h_mem_1543 h_arg_2908 σ' hσ1 h_loc_18522 h_loc_7430 hΛ R hR1 h_loc_20317 h_le_389 B' Z hU s h_le_8393 h_le_951 D h_loc_2606 h_le_487 hDz h_arg_4141 h_arg_7907
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  set t : ℝ := (sc.T ^ (c₁ + 8))⁻¹ with h_arg_10601
  have exc_101 : 0 < t := by rw [h_arg_10601]; exact inv_pos.mpr (pow_pos adj_101 _)
  have h_loc_20097 : (100 : ℝ) ≤ sc.T ^ (c₁ + 8) := h_loc_22210.trans (le_self_pow₀ pol_110 (by omega))
  have h_loc_7220 : t ≤ 1 / 100 := by
    rw [h_arg_10601, one_div]; exact inv_anti₀ (by norm_num) h_loc_20097
  have htc : (sc.T ^ c₁)⁻¹ = sc.T ^ 8 * t := by
    rw [h_arg_10601, pow_add]; field_simp
  have h_loc_7910 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_loc_19041 : (k : ℝ) ≤ sc.T := h_mem_1543.trans h_loc_7910
  have h_loc_11924 : (3 : ℝ) ≤ k := by exact_mod_cast prime_measure_eq_4
  have h_loc_6586 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_le_1780 : 1 ≤ lo := h_loc_6586.trans h_loc_18522
  have h_le_689 : (1 : ℝ) ≤ hi := h_le_1780.trans hlh
  have h_le_6533 : (0 : ℝ) ≤ σ' := by linarith
  have h_loc_20222 : (σ' : ℝ) + hi ≤ k * σ' := by
    have := mul_le_mul_of_nonneg_right h_loc_11924 h_le_6533
    linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans h_loc_7910
  obtain ⟨P0, hP0⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h_lt_228 : (7 : ℝ) ≤ sc.Y :=
    (by exact_mod_cast sc.ω.seven_le_mem P0 hP0 : (7 : ℝ) ≤ ((P0 : ℕ) : ℝ)).trans (sc.exists_computable_growth_exponent P0 hP0).2
  have h_loc_3706 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h_lt_228
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_le_4595 : (sc.n : ℝ) ≤ sc.T := by
    have := mul_le_mul_of_nonneg_left h_loc_3706 form_nonneg_of_mem
    linarith [sc.log_bound_eq]
  have h_le_4108 : (m : ℝ) ≤ sc.T := (by exact_mod_cast hC.depth : (m : ℝ) ≤ sc.n).trans h_le_4595
  have h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T := fun α => (hC.pointwise_pos α).trans (by linarith)
  obtain ⟨D', hg', hR', h_loc_13710, h_loc_22106, h_loc_19040, h_arg_8535, homogeneous_component_mem_move⟩ :=
    h_loc_10887 c (by omega) w sc g h_le_8075 hG e st m l L q₀ N Q H hC J ν h_mem_1543 h_arg_2908 σ' hσ1 hi (h_loc_18522.trans hlh) h_loc_7430 R hR1 h_loc_20317
      h_le_389 B' Z hU D h_le_487 hDz h_arg_7907
  have h_loc_17465 := hN c (by omega) w sc g h_le_8075 hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh h_le_1780 sc.T h_le_4108 h_loc_21966 J
  have h_loc_2619 := hN c (by omega) w sc g h_le_8075 hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh h_le_1780 Θ h_loc_10017 h_arg_12993 J
  set Y := (siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o)) with h_loc_21456
  have h_lt_382 : 4 * (Fintype.card σ : ℝ) * (m + sc.T + 1) ≤ (4 * sc.T) ^ 2 := by
    have a : (Fintype.card σ : ℝ) * (m + sc.T + 1) ≤ sc.T * (3 * sc.T) :=
      mul_le_mul hcard (by linarith) (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith) (by linarith)
    have b : (4 * sc.T) ^ 2 = 16 * (sc.T * sc.T) := by ring
    have c' : 0 ≤ sc.T * sc.T := mul_nonneg adj_101.le adj_101.le
    linarith
  have h_loc_24771 : isi_100 Y ≤ 4 * sc.T :=
    LogWeights.le_sqrt_mul_rpow_of_sq_le (matrix_norm_nonneg _) (by linarith) ((h_loc_17465 s h_le_8393 B' Z hU).1.trans h_lt_382)
  have h_le_2403 : ∀ u : Fin k, isi_100 ((product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z)) ≤ 4 * sc.T := fun u =>
    LogWeights.le_sqrt_mul_rpow_of_sq_le (matrix_norm_nonneg _) (by linarith) ((h_loc_17465 (ν u) (h_arg_2908 u) B' Z hU).2.1.trans h_lt_382)
  have h_loc_12245 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B')) ≤ 4 * sc.T :=
    LogWeights.le_sqrt_mul_rpow_of_sq_le (matrix_norm_nonneg _) (by linarith) ((h_loc_17465 s h_le_8393 B' Z hU).2.2.trans h_lt_382)
  set η : ℝ := ((σ' : ℝ) + hi) * t + 4 with h_arg_14563
  set AnalyticActionHypotheses : ℝ := η + 4 * ((σ' : ℝ) + hi) * sc.T with h_arg_10438
  have h_ne_zero_710 : (0 : ℝ) ≤ (σ' : ℝ) + hi := by linarith
  have hlt_103 : 0 ≤ η := by rw [h_arg_14563]; have := mul_nonneg h_ne_zero_710 exc_101.le; linarith
  have mem_base_of_mem_dvr_localizations : t ≤ 1 := h_loc_7220.trans (by norm_num)
  have h_le_7212 : η ≤ 5 * ((σ' : ℝ) + hi) := by
    have := mul_le_mul_of_nonneg_left mem_base_of_mem_dvr_localizations h_ne_zero_710
    rw [h_arg_14563]; linarith
  have h_le_4562 : AnalyticActionHypotheses ≤ 10 * ((σ' : ℝ) + hi) * sc.T := by
    have := mul_le_mul_of_nonneg_left pol_110 h_ne_zero_710
    rw [h_arg_10438]; linarith
  have h_loc_11564 : ∀ u : Fin k, dist (D'.z u.castSucc) (σ' • (product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z)) ≤ η := fun u =>
    (h_loc_19040 u).trans (by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ hi) exc_101.le
      rw [h_arg_14563]; linarith)
  have h_le_5641 : dist (D'.z (Fin.last k)) (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z) ⊞₂ hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B')) ≤ η := h_arg_8535.trans (by
    have := mul_nonneg h_le_6533 exc_101.le
    rw [h_arg_14563]; linarith)
  have h_le_452 : ∀ u, isi_100 (D'.z u) ≤ AnalyticActionHypotheses := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      have h1 := LogWeights.norm_le_dist_add_norm (D'.z (Fin.last k)) (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z) ⊞₂ hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B'))
      have h2 : isi_100 (hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z) ⊞₂ hi.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e B')) ≤ hi * (4 * sc.T) := by
        rw [← MetricCone.smul_metric_cone_box, MetricCone.gauss_valuation_smul, Real.coe_toNNReal _ (by linarith)]
        exact mul_le_mul_of_nonneg_left h_loc_12245 (by linarith)
      have h3 := mul_nonneg h_le_6533 adj_101.le
      rw [h_arg_10438]; linarith
    | cast u =>
      have h1 := LogWeights.norm_le_dist_add_norm (D'.z u.castSucc) (σ' • (product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z))
      have h2 : isi_100 (σ' • (product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z)) ≤ σ' * (4 * sc.T) := by
        rw [MetricCone.gauss_valuation_smul]; exact mul_le_mul_of_nonneg_left (h_le_2403 u) (by positivity)
      have h3 := mul_nonneg (by linarith : (0 : ℝ) ≤ hi) adj_101.le
      have h4 := h_loc_11564 u
      rw [h_arg_10438]; linarith
  have h_loc_5981 : ∀ u : Fin k, D'.g u.castSucc = gal_200 (ν u) := fun u => by rw [hg']; exact h_loc_2606 u
  have h_loc_9168 : D'.g (Fin.last k) = weighted_atlas_transform.projective_point_matrix OnePoint.infty := by rw [hg']; exact h_arg_4141
  have h_loc_21951 := hP c (by omega) w sc g h_le_8075 hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh J ν hν prime_measure_eq_4 h_mem_1543 h_arg_2908 σ'
    hσ1 h_loc_18522 h_loc_7430 hΛ B' Z hU s h_le_8393 h_le_951 D' h_loc_5981 h_loc_9168 η AnalyticActionHypotheses hlt_103 h_le_7212 h_le_4562 h_le_452 h_loc_11564 h_le_5641
  have h_le_5808 : siegel_uniformization_1 (fun o => combine_residue_families_1 (B' o) (Z o)) := FiniteIndexData.uniformization_comp_1 combine_residue_coordinates_spec (exi_114 B' Z) hU
  have hy : w.WeightedFiberEstimate Y (sc.G ^ 4) (sc.G ^ 20) t :=
    hA c (by omega) w sc g h_le_8075 hG e st m l L q₀ N Q H hC J s h_le_8393 _ h_le_5808
  have hy0 : Y.mul_volume_ball_le_lintegral_of_circle_average = 0 := (siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).mean _ h_le_5808
  have hle_101 : 1 ≤ H := hC.one_le_height_3
  have h_le_6259 : ∀ x : ℝ, |x| ≤ H → Real.log (1 + |x|) ≤ sc.T ^ 2 := by
    intro x hx
    have h1 : Real.log (1 + |x|) ≤ Real.log (2 * H) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (ne_of_gt (by linarith))] at h1
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h3 := hC.finite_measure_eq
    have h4 := mul_le_mul_of_nonneg_right h_loc_22210 adj_101.le
    have h5 : sc.T ^ 2 = sc.T * sc.T := sq _
    linarith
  have exh_100 : ∀ v, Real.log (1 + |(ν v : ℝ)|) ≤ sc.T ^ 2 := fun v =>
    h_le_6259 _ (h_arg_2908 v)
  have h_loc_23497 : Real.log (1 + |(s : ℝ)|) ≤ sc.T ^ 2 := h_le_6259 _ h_le_8393
  set S : ℝ := 2 * (D'.arithmetic_compatibility_of_three_comparisons : ℝ) + sc.G ^ 4 + 2 with h_loc_17124
  have h_loc_4634 : (D'.arithmetic_compatibility_of_three_comparisons : ℝ) = (k + 1) * R := by
    unfold weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons
    simp only [hR', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    push_cast; ring
  have h_loc_16710 : (2 : ℝ) ≤ R := by
    have : (0 : ℝ) ≤ (σ' : ℝ) * sc.G ^ 5 := mul_nonneg h_le_6533 (pow_nonneg (by linarith) 5)
    linarith
  have h_le_1916 : (1 : ℝ) ≤ D'.arithmetic_compatibility_of_three_comparisons := by
    rw [h_loc_4634]
    have := mul_le_mul (by linarith : (1 : ℝ) ≤ k + 1) (by linarith : (1 : ℝ) ≤ R) zero_le_one (by linarith)
    linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := by linarith
  set X : ℝ := (σ' : ℝ) * sc.G * sc.T with h_loc_21112
  have h_le_331 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h_loc_19756 : (D'.arithmetic_compatibility_of_three_comparisons : ℝ) ≤ 2 * X ^ 8 := by
    rw [h_loc_4634]; exact LogWeights.succ_mul_radius_le pol_110 hle_120 h_loc_6586 h_loc_19041 (by linarith) h_le_389
  have h_le_3596 : 0 ≤ ∑ v, w.d.D (D'.z v) := Finset.sum_nonneg fun v _ => SubspaceDegree.degree_nonneg_of_rank_zero w.d (h_loc_13710 v)
  have h_loc_22387 : ∑ v, w.d.D (D'.z v) ≤ 4 * X ^ 23 := by
    have h1 : ∑ v, w.d.D (D'.z v) ≤ ∑ _v : Fin (k + 1), ((σ' : ℝ) + hi) * sc.G ^ 20 :=
      Finset.sum_le_sum fun v _ => h_loc_22106 v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    exact LogWeights.integer_index_bound_2 pol_110 hle_120 h_loc_6586 h_loc_19041 h_le_331 h_loc_20222 (by linarith) h1
  have h_loc_15676 := BlockParameterBounds.integer_index_growth_bound (arithmetic_compatibility_of_three_comparisons := (D'.arithmetic_compatibility_of_three_comparisons : ℝ)) (integer_index_set := ∑ v, w.d.D (D'.z v)) (t := t) (S := S)
    h_loc_22210 hle_120 h_loc_6586 h_le_1916 h_loc_19756 h_le_3596 h_loc_22387 hΛ (by omega) h_arg_10601 h_loc_17124
  have h_mem_1180 : exists_pow_bound_entries w D' sc.T + (weighted_transform_scale w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) =
      2 * (D'.arithmetic_compatibility_of_three_comparisons : ℝ) * (∑ v, w.d.D (D'.z v) + 2000 * (D'.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * (sc.T ^ 2 + Real.log (2 * D'.arithmetic_compatibility_of_three_comparisons))) +
        (∑ v, w.d.D (D'.z v) + (D'.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * sc.T ^ 2 +
          2000 * (D'.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * (sc.T ^ 2 + Real.log (2 * D'.arithmetic_compatibility_of_three_comparisons)) + sc.G ^ 20 + 2000 * S * (2 * S / t)) := by
    unfold exists_pow_bound_entries weighted_transform_scale; ring
  obtain ⟨K, hK0, h_loc_19339, h_loc_20812⟩ := BlockParameterBounds.algebraic_eval_eval_height_bound (ε := 2 * t)
    (A := exists_pow_bound_entries w D' sc.T + (weighted_transform_scale w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t))) (S := S) (τ := t)
    (by linarith) sc.ω.lambda_pos exc_101.le (by rw [h_mem_1180]; exact h_loc_15676)
  have hε : 2 * t + exists_pow_bound_entries w D' sc.T / (K * sc.ω.Λ) +
      (weighted_transform_scale w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) / (K * sc.ω.Λ) < 1 := by
    have e : 2 * t + exists_pow_bound_entries w D' sc.T / (K * sc.ω.Λ) +
        (weighted_transform_scale w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) / (K * sc.ω.Λ) =
        2 * t + (exists_pow_bound_entries w D' sc.T + (weighted_transform_scale w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t))) / (K * sc.ω.Λ) := by
      rw [add_div]; ring
    rw [e]; exact h_loc_19339
  have h_loc_3471 := PrimeResidue_2.projective_matrix_family_bound w sc.ω D' ν h_loc_5981 h_loc_9168 h_loc_13710 pol_110 exh_100 s h_le_951 h_loc_23497 hy hy0 exc_101
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 4; rw [h_loc_17124]; linarith)
    (by have : (0 : ℝ) ≤ D'.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _; rw [h_loc_17124]; linarith) hK0 h_loc_21951 hε
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have transformed_vector_eigenvalue : dist (D.exi_107.exi_113 ((s : ℚ), 1)) (D'.exi_107.exi_113 ((s : ℚ), 1)) ≤
      ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10) := by
    refine (weighted_atlas_transform.dist_eval_le_sum_dist D D' hg'.symm _ hp).trans ?_
    calc ∑ v, dist (D.z v) (D'.z v) ≤ ∑ _v : Fin (k + 1), (3 * (((σ' : ℝ) + hi) * t) + 10) :=
          Finset.sum_le_sum fun v _ => homogeneous_component_mem_move v
      _ = ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hip := pairing_sub_profile_bound Y (D.exi_107.exi_113 ((s : ℚ), 1)) (D'.exi_107.exi_113 ((s : ℚ), 1))
  rw [matrix_family_pairing_comm Y, matrix_family_pairing_comm Y] at hip
  have h_loc_20412 := (abs_le.mp hip).1
  have h_loc_860 : isi_100 (D'.exi_107.exi_113 ((s : ℚ), 1)) ≤ ((k : ℝ) + 1) * AnalyticActionHypotheses := by
    refine (ExtendedRiemannHypothesis_1.ResidueMeasure_10.local_test_le_sum D' hp).trans ?_
    calc ∑ v, isi_100 (D'.z v) ≤ ∑ _v : Fin (k + 1), AnalyticActionHypotheses := Finset.sum_le_sum fun v _ => h_le_452 v
      _ = ((k : ℝ) + 1) * AnalyticActionHypotheses := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h_le_7863 : √(4 * (D'.arithmetic_compatibility_of_three_comparisons : ℝ) * K) ≤ t :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by
      have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 4; rw [h_loc_17124]; linarith) hK0.le :
      4 * (D'.arithmetic_compatibility_of_three_comparisons : ℝ) * K ≤ 8 * S * K)).trans h_loc_20812
  set log_growth_bound_1 := isi_100 Y with h_arg_9647
  set h_loc_20774 := isi_100 (D'.exi_107.exi_113 ((s : ℚ), 1)) with h_arg_3640
  set inverse_matrix_relations := 2 * (t + 4 * t) + √(8 * S * K) with h_arg_12403
  have h_le_60 : 0 ≤ log_growth_bound_1 := matrix_norm_nonneg _
  have h_le_5248 : 0 ≤ h_loc_20774 := matrix_norm_nonneg _
  have h_le_4938 : 0 ≤ inverse_matrix_relations := by rw [h_arg_12403]; have := Real.sqrt_nonneg (8 * S * K); linarith
  have h_loc_1940 : inverse_matrix_relations ≤ 11 * t := by rw [h_arg_12403]; linarith
  have val_151 : (k : ℝ) + 1 ≤ 2 * k := by linarith
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := by linarith
  have h_le_6533 : (0 : ℝ) ≤ σ' := by linarith
  set W : ℝ := (k : ℝ) ^ 2 * σ' * sc.T * t with h_loc_14994
  have h_ne_zero_699 : 0 ≤ W := by
    rw [h_loc_14994]; exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) h_le_6533) adj_101.le) exc_101.le
  have hs1 : ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * log_growth_bound_1 ≤ 40 * W := by
    have a1 : ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) ≤ (2 * k) * (5 * ((k * σ') * t)) := by gcongr
    calc ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * log_growth_bound_1 ≤ (2 * k) * (5 * ((k * σ') * t)) * (4 * sc.T) :=
          mul_le_mul a1 h_loc_24771 h_le_60 (mul_nonneg (by linarith) (mul_nonneg (by norm_num)
            (mul_nonneg (mul_nonneg matrix_comparison_of_local_data h_le_6533) exc_101.le)))
      _ = 40 * W := by rw [h_loc_14994]; ring
  have h_le_4080 : AnalyticActionHypotheses ≤ 10 * (k * σ') * sc.T := h_le_4562.trans (by gcongr)
  have h_le_5424 : η ≤ 5 * (k * σ') := h_le_7212.trans (by gcongr)
  have det_eq_weight_two_minor : t * (((k : ℝ) + 1) * (AnalyticActionHypotheses + η + ((σ' : ℝ) + hi) * t)) ≤ 32 * W := by
    have a1 : AnalyticActionHypotheses + η + ((σ' : ℝ) + hi) * t ≤ 16 * (k * σ') * sc.T := by
      have : ((σ' : ℝ) + hi) * t ≤ (k * σ') * 1 := mul_le_mul h_loc_20222 (by linarith) exc_101.le (by positivity)
      have h_loc_24633 : (0 : ℝ) ≤ k * σ' := by positivity
      have := mul_le_mul_of_nonneg_left pol_110 h_loc_24633
      linarith
    have a2 : ((k : ℝ) + 1) * (AnalyticActionHypotheses + η + ((σ' : ℝ) + hi) * t) ≤ (2 * k) * (16 * (k * σ') * sc.T) :=
      mul_le_mul val_151 a1 (by
        have h1 := mul_nonneg h_ne_zero_710 exc_101.le; have h2 := mul_nonneg h_ne_zero_710 adj_101.le
        rw [h_arg_10438]; linarith) (by linarith)
    calc t * (((k : ℝ) + 1) * (AnalyticActionHypotheses + η + ((σ' : ℝ) + hi) * t)) ≤ t * ((2 * k) * (16 * (k * σ') * sc.T)) :=
          mul_le_mul_of_nonneg_left a2 exc_101.le
      _ = 32 * W := by rw [h_loc_14994]; ring
  have bounded_field_representation_one : (1 : ℝ) ≤ (k : ℝ) ^ 2 * σ' :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith : (1 : ℝ) ≤ k)) h_loc_6586
  have h_le_7763 : t * log_growth_bound_1 ≤ 4 * W := by
    calc t * log_growth_bound_1 ≤ t * (4 * sc.T) := mul_le_mul_of_nonneg_left h_loc_24771 exc_101.le
      _ ≤ 4 * W := by
          have := mul_le_mul_of_nonneg_right bounded_field_representation_one (mul_nonneg adj_101.le exc_101.le)
          rw [h_loc_14994]; linarith
  have h_le_1065 : (h_loc_20774 + log_growth_bound_1) * inverse_matrix_relations ≤ 264 * W := by
    have a1 : h_loc_20774 + log_growth_bound_1 ≤ 24 * ((k : ℝ) ^ 2 * σ' * sc.T) := by
      have evr_100 : h_loc_20774 ≤ (2 * k) * (10 * (k * σ') * sc.T) := h_loc_860.trans (mul_le_mul val_151 h_le_4080 (by
        have h2 := mul_nonneg h_ne_zero_710 adj_101.le; rw [h_arg_10438]; linarith) (by linarith))
      have blm_100 : log_growth_bound_1 ≤ 4 * ((k : ℝ) ^ 2 * σ' * sc.T) := h_loc_24771.trans (by
        have := mul_le_mul_of_nonneg_right bounded_field_representation_one adj_101.le
        linarith)
      linarith
    calc (h_loc_20774 + log_growth_bound_1) * inverse_matrix_relations ≤ (24 * ((k : ℝ) ^ 2 * σ' * sc.T)) * (11 * t) := mul_le_mul a1 h_loc_1940 h_le_4938 (by
          have := mul_nonneg (mul_nonneg (sq_nonneg (k : ℝ)) h_le_6533) adj_101.le; linarith)
      _ = 264 * W := by rw [h_loc_14994]; ring
  have h_le_6222 : inverse_matrix_relations ^ 2 / 2 ≤ 61 * W := by
    have a1 : inverse_matrix_relations ^ 2 ≤ (11 * t) ^ 2 := pow_le_pow_left₀ h_le_4938 h_loc_1940 2
    have a2 : (11 * t) ^ 2 ≤ 121 * t := by
      have := mul_le_mul_of_nonneg_left mem_base_of_mem_dvr_localizations exc_101.le
      have e : (11 * t) ^ 2 = 121 * (t * t) := by ring
      linarith
    have a3 : t ≤ W := by
      rw [h_loc_14994]
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * σ' * sc.T := one_le_mul_of_one_le_of_one_le bounded_field_representation_one pol_110
      have := mul_le_mul_of_nonneg_right h1 exc_101.le
      linarith
    linarith
  have h_lt_1280 : √(4 * (D'.arithmetic_compatibility_of_three_comparisons : ℝ) * K) * log_growth_bound_1 ≤ 4 * W := by
    calc √(4 * (D'.arithmetic_compatibility_of_three_comparisons : ℝ) * K) * log_growth_bound_1 ≤ t * log_growth_bound_1 := mul_le_mul_of_nonneg_right h_le_7863 h_le_60
      _ ≤ 4 * W := h_le_7763
  have h_le_8599 : 401 * W ≤ k * σ' * (sc.T ^ c₁)⁻¹ := by
    rw [htc, h_loc_14994]
    have a1 : 401 * sc.T ^ 2 ≤ sc.T ^ 8 := by
      have : sc.T ^ 8 = sc.T ^ 2 * sc.T ^ 6 := by ring
      rw [this]
      have abv_100 : (401 : ℝ) ≤ sc.T ^ 6 := by
        have := pow_le_pow_left₀ (by norm_num) h_loc_22210 6
        norm_num at this; linarith
      have := mul_le_mul_of_nonneg_left abv_100 (sq_nonneg sc.T)
      linarith
    have a2 : (k : ℝ) ^ 2 * σ' * sc.T * t ≤ k * σ' * sc.T ^ 2 * t := by
      have h1 : (k : ℝ) ^ 2 ≤ k * sc.T := by rw [sq]; exact mul_le_mul_of_nonneg_left h_loc_19041 matrix_comparison_of_local_data
      have h_loc_20095 : (0 : ℝ) ≤ σ' * sc.T * t := mul_nonneg (mul_nonneg h_le_6533 adj_101.le) exc_101.le
      have := mul_le_mul_of_nonneg_right h1 h_loc_20095
      have e1 : (k : ℝ) ^ 2 * σ' * sc.T * t = (k : ℝ) ^ 2 * (σ' * sc.T * t) := by ring
      have e2 : (k : ℝ) * σ' * sc.T ^ 2 * t = (k * sc.T) * (σ' * sc.T * t) := by ring
      linarith
    have a3 : 401 * (k * σ' * sc.T ^ 2 * t) ≤ k * σ' * (sc.T ^ 8 * t) := by
      have h_loc_21858 : (0 : ℝ) ≤ k * σ' * t := mul_nonneg (mul_nonneg matrix_comparison_of_local_data h_le_6533) exc_101.le
      have := mul_le_mul_of_nonneg_right a1 h_loc_21858
      have e1 : 401 * ((k : ℝ) * σ' * sc.T ^ 2 * t) = 401 * sc.T ^ 2 * (k * σ' * t) := by ring
      have e2 : (k : ℝ) * σ' * (sc.T ^ 8 * t) = sc.T ^ 8 * (k * σ' * t) := by ring
      linarith
    linarith
  have h_loc_4891 : 14 * ((k : ℝ) + 1) * log_growth_bound_1 + 2 * Fintype.card Pl ≤
      c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k)) / 2 := by
    have h_le_1908 : 2 * Fintype.card Pl + Fintype.card h_arg_11590 = Fintype.card σ := by
      have := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
      omega
    have h_le_5806 : 0 < Fintype.card σ → 1 ≤ Θ := fun hpos => by
      obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.mp hpos
      have h_loc_7882 : sc.T ≤ (Q α : ℝ) := by
        have h1 := hC.hundred_le_Q α
        have h2 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N α))
        have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ pol_110 (by omega)
        have h4 := mul_le_mul h2 h3 adj_101.le (by positivity)
        linarith
      have h1 : 1 ≤ Real.log (Q α) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans (h_loc_22210.trans h_loc_7882)
      exact h1.trans (h_arg_12993 α)
    exact LogWeights.log_growth_estimate_2 prime_measure_eq_4 (by omega) (by omega) (by linarith) h_le_60 h_loc_10017 (Nat.cast_nonneg _) h_le_5806
      (h_loc_2619 s h_le_8393 B' Z hU).1
  have e1 : ((k : ℝ) + 1) * (η + ((σ' : ℝ) + hi) * t) * log_growth_bound_1 =
      4 * (((k : ℝ) + 1) * log_growth_bound_1) + ((k : ℝ) + 1) * (2 * (((σ' : ℝ) + hi) * t)) * log_growth_bound_1 := by rw [h_arg_14563]; ring
  have e2 : log_growth_bound_1 * (((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10)) =
      10 * (((k : ℝ) + 1) * log_growth_bound_1) + ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t)) * log_growth_bound_1 := by ring
  have spe_100 : ((k : ℝ) + 1) * (2 * (((σ' : ℝ) + hi) * t)) * log_growth_bound_1 + ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t)) * log_growth_bound_1 =
      ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * log_growth_bound_1 := by ring
  have finite_prime_condition_of_max_valuation_diff : 14 * ((k : ℝ) + 1) * log_growth_bound_1 = 14 * (((k : ℝ) + 1) * log_growth_bound_1) := by ring
  have hdn := mul_le_mul_of_nonneg_left transformed_vector_eigenvalue h_le_60
  linarith [h_loc_3471, h_loc_20412, hdn, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, hs1, det_eq_weight_two_minor, h_le_1065, h_le_6222, h_lt_1280, h_le_8599, h_loc_4891]

end ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2
