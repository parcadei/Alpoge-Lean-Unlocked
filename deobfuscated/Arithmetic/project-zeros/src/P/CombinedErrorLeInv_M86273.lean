module

public import P.RationalBoxApproximation_M51188
public import P.CombineResidueCoordinatesSpec_M58629
public import P.PrimeUltrascaleBounds_M93821
public import P.NegMulErrorBound_M48366
public import P.LocalExponentSumSubCorrection_M52190
public import P.ExistsMeasureScaleThreshold_M71258
public import P.ExistsUniformMatrixExponent_M82134
public import P.HeightLeOfSumBounds_M99637
public import P.LogarithmicProductBound_M58205
public import P.ProductMeasureIndependence_M99286

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FiniteIndex_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

private theorem combined_error_le_inv {T M F t ε : ℝ} (hT : 2 ≤ T) (hε : ε = ((T ^ 20)⁻¹) ^ 2)
    (h_loc_11725 : M ≤ T) (hF0 : 0 ≤ F) (h_le_5388 : F ≤ T) (ht : T ^ 40 ≤ t) :
    100 * (ε + √(ε + 100 * M * F / t) + √((ε + ε + 1 / t) * (F + 1)) + ε + 1 / t) ≤ 1 / T := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have h_le_5742 : (2 : ℝ) ^ 18 ≤ T ^ 18 := pow_le_pow_left₀ (by norm_num) hT 18
  have hu : T ^ 2 * 2 ^ 18 ≤ T ^ 20 := by
    have : T ^ 20 = T ^ 2 * T ^ 18 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left h_le_5742 (by positivity)
  have hu0 : 0 < T ^ 20 := by positivity
  set s : ℝ := (T ^ 20)⁻¹ with h_arg_579
  have hs0 : 0 < s := inv_pos.2 hu0
  have finite_family_of_valuation_bound : s * T ^ 20 = 1 := inv_mul_cancel₀ hu0.ne'
  have hu1 : 1 ≤ T ^ 20 := one_le_pow₀ pol_110
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hu1
  have h_le_4573 : s ^ 2 ≤ T * s := by nlinarith
  have exc_101 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1t : 1 / t ≤ s ^ 2 := by
    have hlo_139 : T ^ 40 = (T ^ 20) ^ 2 := by ring
    rw [h_arg_579, inv_pow, ← hlo_139, one_div]
    exact inv_anti₀ (by positivity) ht
  have h_ne_zero_65 : 0 ≤ 1 / t := by positivity
  have coordinate_polynomial_5 : M * F ≤ T ^ 2 := by
    have := mul_le_mul h_loc_11725 h_le_5388 hF0 (by linarith)
    nlinarith
  have hA : ε + 100 * M * F / t ≤ (11 * T * s) ^ 2 := by
    have e1 : 100 * M * F / t = 100 * (M * F) * (1 / t) := by ring
    have e2 : 100 * (M * F) * (1 / t) ≤ 100 * T ^ 2 * s ^ 2 := by
      have := mul_le_mul coordinate_polynomial_5 h1t h_ne_zero_65 (by positivity)
      nlinarith
    have spe_100 : s ^ 2 ≤ T ^ 2 * s ^ 2 := le_mul_of_one_le_left (sq_nonneg s) (by nlinarith)
    rw [e1, hε]
    nlinarith [e2, spe_100]
  have hB : (ε + ε + 1 / t) * (F + 1) ≤ (3 * T * s) ^ 2 := by
    have e1 : ε + ε + 1 / t ≤ 3 * s ^ 2 := by rw [hε]; linarith
    have e2 : F + 1 ≤ 2 * T := by linarith
    have := mul_le_mul e1 e2 (by linarith) (by positivity)
    nlinarith
  have hA' : √(ε + 100 * M * F / t) ≤ 11 * T * s :=
    (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (by positivity))
  have hB' : √((ε + ε + 1 / t) * (F + 1)) ≤ 3 * T * s :=
    (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_sq (by positivity))
  have hfin : 1700 * T * s ≤ 1 / T := by
    rw [le_div_iff₀ adj_101]
    have : 1700 * T ^ 2 * s ≤ T ^ 20 * s := mul_le_mul_of_nonneg_right (by nlinarith) hs0.le
    nlinarith
  linarith [hε, hA', hB', hfin, h1t, h_le_4573]

theorem exists_endpoint_scale_threshold_1 (hS : galois_field_measure_condition) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      BlockNormalForm.PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo' hi' : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') → hi' ≤ 19 / 10 * lo' → lo' ≤ hi' →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ v, (|ν v| : ℝ) ≤ H) →
    ∀ (t : ℝ≥0), sc.T ^ c ≤ (t : ℝ) → (t : ℝ) ≤ lo' → 4 * hi' ≤ k * t → ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (t : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, lattice_point_condition ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) →
      isi_100 ((has_100 hν (s, 1) t R fun v => BlockNormalForm.box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v) N).Y Z) ≤
        isi_100 ((has_100 hν (s, 1) t R fun v => BlockNormalForm.siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y
          fun o => combine_residue_families_1 (B' o) (Z o)) + prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
  obtain ⟨coordinate_transform, hB⟩ := BlockNormalForm.ResidueMeasures_1.exists_measure_scale_threshold_1 hS 40
  obtain ⟨cS, h_loc_22687⟩ := BlockNormalForm.exists_uniform_matrix_exponent hS 40
  obtain ⟨nat_matrix_to_real, hR⟩ := BlockNormalForm.ResidueAverages.exists_induction_threshold hS 40
  refine ⟨coordinate_transform + cS + nat_matrix_to_real + 40, ?_⟩
  intro c hc w sc g h_loc_2635 hG σ Pl h_arg_11590 _ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo' hi' hsupp hhi h_loc_12016 J k ν hν hk
    h_mem_1543 h_arg_2908 t h_loc_10696 h_loc_13867 prime_condition_of_integral_matrix hΛ R hR1 h_le_389 s hs h_le_8393 B' Z h_loc_24924
  have polynomial_relation_iff : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hC.prime.two_le) hC.prime_le_scale
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have hme_102 : sc.T ^ 40 ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
  have h_le_2465 : sc.T ^ 40 ≤ (t : ℝ) := hme_102.trans h_loc_10696
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ (t : ℝ) := (one_le_pow₀ pol_110).trans h_le_2465
  have h_loc_21032 : (1 : ℝ≥0) ≤ t := by exact_mod_cast mem_base_of_mem_dvr_localizations
  have exc_101 : (0 : ℝ≥0) < t := lt_of_lt_of_le one_pos h_loc_21032
  set ε : ℝ := (sc.T ^ 40)⁻¹ with h_arg_3884
  have hε0 : 0 ≤ ε := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [mul_comm (t : ℝ) (sc.G ^ 5)]
  have hrange := fun v => hR c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H hC J (ν v) (h_arg_2908 v) _ hρ
  have eval2_smul_of_is_homogeneous := h_loc_22687 c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H hC lo' hi' hsupp hhi h_loc_12016 J ν hν hk h_mem_1543 h_arg_2908 t
    h_loc_21032 h_loc_13867 prime_condition_of_integral_matrix hΛ R hR1 h_le_389 s hs h_le_8393 B' Z h_loc_24924
  have h₀ : ∀ v, dist ((BlockNormalForm.siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ((BlockNormalForm.box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v) N).Y Z ⊞₂
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ ε := fun v =>
    hB c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H hC J (ν v) (h_arg_2908 v) B' Z h_loc_24924
  have hK := prime_power_residue_family_condition.lattice_coefficient_estimate (by omega : 0 < k) hν hs exc_101 (R := R)
    (fun v => BlockNormalForm.siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v))
    (fun v => BlockNormalForm.box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v) N)
    (fun V : Box Q × Box N => combine_residue_families_1 V.1 V.2) BlockNormalForm.combine_residue_coordinates_spec (e₀ := ε)
    (e₁ := ε + 100 * Fintype.card σ * √(∑ α, Real.log (Q α)) / t)
    (o := ε) hε0 hε0 (fun v => (hrange v).1) (fun v => (hrange v).2) (B := B') (X := Z) h_loc_24924 h₀ eval2_smul_of_is_homogeneous
  have h_loc_250 := BlockNormalForm.ResidueAverages.local_test_of_valuation_matrix w B' Z h_loc_24924
  have hF0 : 0 ≤ isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') := matrix_norm_nonneg _
  have hsq : √(∑ α, Real.log (Q α)) = isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') := by
    rw [← h_loc_250, Real.sqrt_sq hF0]
  rw [hsq] at hK
  have h_loc_11725 : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_loc_15213 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.pointwise_pos α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have h_le_5388 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ sc.T := by
    have h2 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ^ 2 ≤ sc.T ^ 2 := by
      rw [h_loc_250]
      have := mul_le_mul_of_nonneg_right h_loc_11725 (by linarith : (0 : ℝ) ≤ sc.T / 100)
      nlinarith
    exact (pow_le_pow_iff_left₀ hF0 (by linarith) two_ne_zero).1 h2
  have h_loc_9726 := combined_error_le_inv (ε := ε) polynomial_relation_iff (by rw [h_arg_3884]; ring) h_loc_11725 hF0 h_le_5388 h_le_2465
  generalize (FiniteIndexData.has_100 hν (s, 1) t R fun v => BlockNormalForm.box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v) N).Y Z = definable_exists_of_reindexing
    at hK ⊢
  generalize (FiniteIndexData.has_100 hν (s, 1) t R fun v => BlockNormalForm.siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y
    (fun o => combine_residue_families_1 (B' o) (Z o)) = derivation_expansion_with_integral_remainder at hK ⊢
  generalize witt_lift_matrix_condition w.A.toNormalizedMeasureAction B' = twisted_mul_iterate at hK h_loc_9726
  have h_loc_16003 : isi_100 definable_exists_of_reindexing ≤ isi_100 derivation_expansion_with_integral_remainder + dist (derivation_expansion_with_integral_remainder ⊞₂ twisted_mul_iterate) (definable_exists_of_reindexing ⊞₂ twisted_mul_iterate) := by
    have h1 : isi_100 definable_exists_of_reindexing = dist twisted_mul_iterate (definable_exists_of_reindexing ⊞₂ twisted_mul_iterate) := by rw [Ari_102.MetricCone.binary_sum_comm, Ari_102.MetricCone.dist_add_right_1]
    have h2 : isi_100 derivation_expansion_with_integral_remainder = dist twisted_mul_iterate (derivation_expansion_with_integral_remainder ⊞₂ twisted_mul_iterate) := by rw [Ari_102.MetricCone.binary_sum_comm, Ari_102.MetricCone.dist_add_right_1]
    rw [h1, h2]
    exact dist_triangle _ _ _
  have hlo_101 : 1 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  linarith

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FiniteIndex_2
