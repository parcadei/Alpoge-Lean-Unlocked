module
public import P.LargeScaleUniformEstimate_M53687
public import P.ExistsMeasureScaleThreshold_M71258
public import P.ExistsUniformMatrixExponent_M82134
public import P.HeightLeOfSumBounds_M99637
public import P.SiegelUniformizationApply_M05502
public import P.LogarithmicProductBound_M58205
public import P.NonnegOfInvariantApproximation_M63565
public import P.SevenLeScale_M02033
public import P.QuadraticParameterEstimate_M17179
public import P.ProductMeasureIndependence_M99286
public import P.ProductDimensionEstimate_M25807

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

namespace FiniteMeasureChoice

theorem quadratic_error_absorption {M P m Θ T F ε y2 s2 : ℝ} (first_period_eq : 0 ≤ M) (hP : P ≤ M) (hm0 : 0 ≤ m)
    (hT : 2 ≤ T) (h_loc_11725 : M ≤ T) (congruent_one_pow : ε ≤ 1) (hF0 : 0 ≤ F) (hsq : s2 ≤ M * m)
    (hy2 : y2 ≤ s2 + P * m + ε) (h_arg_10474 : F ^ 2 ≤ M * Θ) (h_le_5388 : F ^ 2 ≤ M * (T / 100))
    (h_mem_2233 : M = 0 ∨ (1 ≤ M ∧ m * 0.69 + 1 ≤ Θ ∧ m * 0.69 + 1 ≤ T / 100)) :
    1 ≤ M ^ 2 * Θ + 1 ∧ M * F ≤ M ^ 2 * Θ + 1 ∧ F + 1 ≤ 2 * (M ^ 2 * Θ + 1) ∧ F ≤ T ∧
      y2 ≤ 4 * (M ^ 2 * Θ + 1) ∧ y2 ≤ T ^ 2 := by
  have adj_101 : 0 ≤ T := by linarith
  have integral_base_eq : 4 ≤ T ^ 2 := by nlinarith
  have h_loc_542 : P * m ≤ M * m := mul_le_mul_of_nonneg_right hP hm0
  have h_le_1203 : 0 ≤ M * m := mul_nonneg first_period_eq hm0
  rcases h_mem_2233 with hM | ⟨hM1, h_arg_5601, hTm⟩
  · subst hM
    have dimension_eq_1 : F ^ 2 ≤ 0 := by simpa using h_arg_10474
    have h_loc_4150 : F = 0 := by nlinarith [sq_nonneg F]
    subst h_loc_4150
    refine ⟨by simp, by simp, by norm_num, adj_101, ?_, ?_⟩
    · simp at hsq h_loc_542; linarith
    · simp at hsq h_loc_542; linarith
  · have h_le_5806 : 1 ≤ Θ := by linarith [mul_nonneg hm0 (by norm_num : (0 : ℝ) ≤ 0.69)]
    have h_le_3767 : 0 ≤ Θ := by linarith
    have h_le_8169 : 1 ≤ M * Θ := one_le_mul_of_one_le_of_one_le hM1 h_le_5806
    have h_loc_10984 : M ≤ M * M := le_mul_of_one_le_left first_period_eq hM1
    have h_le_7628 : M * Θ ≤ M ^  2 * Θ := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right h_loc_10984 h_le_3767
    have h_le_7982 : 0 ≤ M * Θ := by linarith
    have h_le_3971 : F ≤ M * Θ := by
      have h2 : F ^ 2 ≤ (M *    Θ) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ hF0 h_le_7982 two_ne_zero).1 h2
    have h_loc_10809 : F ≤ T := by
      have h2 : F ^ 2 ≤ T ^     2 := by
        have := mul_le_mul_of_nonneg_right h_loc_11725 (by linarith : (0 : ℝ) ≤ T / 100)
        nlinarith
      exact (pow_le_pow_iff_left₀ hF0 adj_101 two_ne_zero).1 h2
    have coordinate_polynomial_5 : M * F ≤ M ^ 2 * Θ := by
      calc M * F ≤ M * (M *     Θ) := mul_le_mul_of_nonneg_left h_le_3971 first_period_eq
        _ = M ^ 2 * Θ := by     ring
    have h_monic_27 : M * (m * 0.69) ≤ M * Θ := mul_le_mul_of_nonneg_left (by linarith) first_period_eq
    have h_le_3685 : M * m ≤ T *  m := mul_le_mul_of_nonneg_right h_loc_11725 hm0
    have h_le_7278 : T * (m * 0.69) ≤ T * (T / 100) := mul_le_mul_of_nonneg_left (by linarith) adj_101
    refine ⟨by linarith, by     linarith, by linarith, h_loc_10809, ?_, ?_⟩
    · nlinarith
    · nlinarith

end FiniteMeasureChoice

private theorem endpoint_weight_estimate {c c' : ℕ} (hcc : c ≤ c') {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (hT : (100 : ℝ) ≤ sc.T)
    (h_mem_2083 : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl h_arg_11590 σ : Type} [Fintype σ] {e : endpoint_order_condition Pl h_arg_11590 σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : PrimeUltrascaleBounds c' sc g e st m l L q₀ N Q H) :
    PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have hme_102 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ pol_110 hcc
  have h_le_8613 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_mem_2083 hcc
  refine { h with eight_le_level := fun α => ?_, hundred_le_Q := fun α => ?_, measure_family := fun α => ?_, mul_weight_bound := fun π => ?_ }
  · have h1 := h.eight_le_level α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.hundred_le_Q α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.measure_family α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.mul_weight_bound π
    have hH : 0 ≤ H := le_trans zero_le_one h.one_le_height_3
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

set_option maxHeartbeats 800000 in
theorem exists_uniform_family_exponent (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, FiniteIndexData.lattice_point_condition ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) → ∀ Z : characteristic_locus → Box N, siegel_uniformization_1 Z →
      isi_100 ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v => box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v) N).Y Z) ^ 2 ≤
        stage_measure_bound sc.n st - 2 * aggregate_weight e sc.n st / (k * σ') +
          2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
          c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) + (sc.T ^ c₁)⁻¹ := by
  obtain ⟨coordinate_transform, hB⟩ := ResidueMeasures_1.exists_measure_scale_threshold_1 hS (2 * c₁ + 60)
  obtain ⟨cS, h_loc_22687⟩ := exists_uniform_matrix_exponent hS (2 * c₁ + 60)
  obtain ⟨cN, hN⟩ := ResidueAverages.exists_pair_measure_threshold hS (2 * c₁ + 60)
  obtain ⟨nat_matrix_to_real, hR⟩ := ResidueAverages.exists_induction_threshold hS (2 * c₁ + 60)
  refine ⟨coordinate_transform + cS + cN + nat_matrix_to_real + 4000000 * (cN + 1) + 2 * cN + 160000 + 4000000, ?_⟩
  intro c hc w sc g h_loc_2635 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hsupp hhi h_loc_12016 J k ν hν hk h_mem_1543
    h_arg_2908 σ' hσ1 h_loc_18522 h_loc_7430 hΛ R hR1 h_le_389 s hs h_le_8393 Θ hΘ Z int_109
  obtain ⟨B', h_loc_24924⟩ := ResidueAverages.product_measure_independence Q Z int_109
  have polynomial_relation_iff : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hC.prime.two_le) hC.prime_le_scale
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ (σ' : ℝ) := by exact_mod_cast hσ1
  have exc_101 : (0 : ℝ≥0) < σ' := lt_of_lt_of_le one_pos hσ1
  have h_le_1780 : (1 : ℝ) ≤ lo := le_trans mem_base_of_mem_dvr_localizations h_loc_18522
  have hε0 : 0 ≤ (sc.T ^ (2 * c₁ + 60))⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have congruent_one_pow : (sc.T ^ (2 * c₁ + 60))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  obtain ⟨hsq, con_105, hPl, h_loc_2990⟩ := ResidueAverages.order_condition_slice_bound (by omega : 1 ≤ c) hC hsupp h_le_1780 hhi
  have h₀ : ∀ v, dist ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v) N).Y Z ⊞₂
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤ (sc.T ^ (2 * c₁ + 60))⁻¹ := fun v =>
    hB c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H hC J (ν v) (h_arg_2908 v) B' Z h_loc_24924
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / (σ' : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [mul_comm (σ' : ℝ) (sc.G ^ 5)]
  have hrange := fun v => hR c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H hC J (ν v) (h_arg_2908 v) _ hρ
  have eval2_smul_of_is_homogeneous := h_loc_22687 c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H hC lo hi hsupp hhi h_loc_12016 J ν hν hk h_mem_1543 h_arg_2908 σ'
    hσ1 h_loc_18522 h_loc_7430 hΛ R hR1 h_le_389 s hs h_le_8393 B' Z h_loc_24924
  have hK := prime_power_residue_family_condition.lattice_coefficient_estimate (by omega : 0 < k) hν hs exc_101 (R := R)
    (fun v => siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v))
    (fun v => box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v) N)
    (fun V : Box Q × Box N => combine_residue_families_1 V.1 V.2) combine_residue_coordinates_spec (e₀ := (sc.T ^ (2 * c₁ + 60))⁻¹)
    (e₁ := (sc.T ^ (2 * c₁ + 60))⁻¹ + 100 * Fintype.card σ * √(∑ α, Real.log (Q α)) / σ')
    (o := (sc.T ^ (2 * c₁ + 60))⁻¹) hε0 hε0
    (fun v => (hrange v).1) (fun v => (hrange v).2) (B := B') (X := Z) h_loc_24924 h₀ eval2_smul_of_is_homogeneous
  have h_loc_250 := ResidueAverages.local_test_of_valuation_matrix w B' Z h_loc_24924
  set F : ℝ := √(∑ α, Real.log (Q α)) with h_loc_13165
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have h_loc_12245 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') = F := by
    rw [h_loc_13165, ← h_loc_250, Real.sqrt_sq (matrix_norm_nonneg _)]
  have hK' : dist ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v => siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y
        (fun o => combine_residue_families_1 (B' o) (Z o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B')
      ((FiniteIndexData.has_100 hν (s, 1) σ' R fun v => box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v) N).Y Z ⊞₂
        witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') ≤
      100 * ((sc.T ^ (2 * c₁ + 60))⁻¹ + √((sc.T ^ (2 * c₁ + 60))⁻¹ + 100 * Fintype.card σ * F / σ') +
        √(((sc.T ^ (2 * c₁ + 60))⁻¹ + (sc.T ^ (2 * c₁ + 60))⁻¹ + 1 / σ') * (F + 1)) +
        (sc.T ^ (2 * c₁ + 60))⁻¹ + 1 / σ') := by
    have hK2 := hK
    rw [h_loc_12245] at hK2
    exact hK2
  have hle_103 : cN ≤ c := by omega
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_le_8034 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := h_loc_2635.2.2.2.1
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T :=
    one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ h_le_8034) hβ) h_le_8034
  have h_mem_1528 : (0 : ℝ) ≤ sc.Y := by
    have h1 := h_loc_2635.2.2.2.2.1
    have h2 := sc.lower_scale_le_height
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := pow_nonneg (by linarith) _
    linarith
  have h_le_4422 : (g.β * sc.T) ^ cN ≤ sc.G := le_trans (pow_le_pow_right₀ h_loc_8098 hle_103) hG
  have h_loc_13869 : ((σ' : ℝ) * sc.G * sc.T) ^ cN ≤ sc.ω.Λ := by
    have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := le_trans (one_le_pow₀ h_loc_8098) hG
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le mem_base_of_mem_dvr_localizations continuous_matrix_eq) h_le_8034
    exact le_trans (pow_le_pow_right₀ h1 hle_103) hΛ
  obtain ⟨hy1, hy2⟩ := hN cN le_rfl w sc g (com_125.FiniteMeasureScaleBounds.mono hle_103 h_loc_2635) h_le_4422 e st m l L q₀ N Q H
    (endpoint_weight_estimate hle_103 h_loc_22210 h_loc_8098 h_mem_1528 hC) lo hi hsupp hhi h_loc_12016 J ν hν hk h_mem_1543 h_arg_2908 σ'
    hσ1 h_loc_18522 h_loc_7430 h_loc_13869 R hR1 h_le_389 s hs h_le_8393 B' Z h_loc_24924
  generalize hX : (FiniteIndexData.has_100 hν (s, 1) σ' R fun v => box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v) N).Y Z = definable_exists_of_reindexing
    at hK' ⊢
  generalize hY : (FiniteIndexData.has_100 hν (s, 1) σ' R fun v => siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν v)).Y
    (fun o => combine_residue_families_1 (B' o) (Z o)) = derivation_expansion_with_integral_remainder at hK' hy1 hy2
  generalize h_loc_15404 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction B' = twisted_mul_iterate at hK'
  have h_loc_16003 : isi_100 definable_exists_of_reindexing ≤ isi_100 derivation_expansion_with_integral_remainder + dist (derivation_expansion_with_integral_remainder ⊞₂ twisted_mul_iterate) (definable_exists_of_reindexing ⊞₂ twisted_mul_iterate) := by
    have h1 : isi_100 definable_exists_of_reindexing = dist twisted_mul_iterate (definable_exists_of_reindexing ⊞₂ twisted_mul_iterate) := by rw [binary_sum_comm, dist_add_right_1]
    have h2 : isi_100 derivation_expansion_with_integral_remainder = dist twisted_mul_iterate (derivation_expansion_with_integral_remainder ⊞₂ twisted_mul_iterate) := by rw [binary_sum_comm, dist_add_right_1]
    rw [h1, h2]
    exact dist_triangle _ _ _
  have h_loc_11725 : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_loc_4796 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * Θ := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => hΘ α
      _ = Fintype.card σ * Θ := by simp
  have h_loc_15213 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.pointwise_pos α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have h_loc_5194 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_loc_25100 : F ^ 2 = ∑ α, Real.log (Q α) := by rw [← h_loc_12245]; exact h_loc_250
  have h_mem_2233 : (Fintype.card σ : ℝ) = 0 ∨ (1 ≤ (Fintype.card σ : ℝ) ∧ (m : ℝ) * 0.69 + 1 ≤ Θ ∧
      (m : ℝ) * 0.69 + 1 ≤ sc.T / 100) := by
    rcases isEmpty_or_nonempty σ with h_loc_19962 | ⟨⟨α₀⟩⟩
    · left
      have := h_loc_19962
      simp
    · right
      have h_loc_17018 : (m : ℝ) * 0.69 ≤ (m : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left h_loc_5194.le hm0
      exact ⟨by exact_mod_cast Fintype.card_pos_iff.2 ⟨α₀⟩, by linarith [(h_loc_2990 α₀).trans (hΘ α₀)],
        by linarith [(h_loc_2990 α₀).trans (hC.pointwise_pos α₀)]⟩
  obtain ⟨E, h_loc_18443⟩ : ∃ E : ℝ, E = (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) / (σ' : ℝ) :=
    ⟨_, rfl⟩
  rw [← h_loc_18443] at hy1 hy2
  have h_loc_1940 : 0 ≤ E := by rw [h_loc_18443]; positivity
  have h_loc_12910 : 1 ≤ √(σ' : ℝ) := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(σ' : ℝ) := Real.sqrt_le_sqrt mem_base_of_mem_dvr_localizations
  have h_loc_7589 : √(σ' : ℝ) ≤ σ' := by
    have h := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ σ')
    calc √(σ' : ℝ) = √(σ' : ℝ) * 1 := (mul_one _).symm
      _ ≤ √(σ' : ℝ) * √(σ' : ℝ) := mul_le_mul_of_nonneg_left h_loc_12910 (Real.sqrt_nonneg _)
      _ = σ' := h
  have hmn : (m : ℝ) ≤ sc.n := by exact_mod_cast hC.depth
  have hP0 : 0 ≤ 2 * (Fintype.card Pl : ℝ) * (hi ^ 2 * Real.log 2) :=
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by norm_num)))
  have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hmn hP0]
  have hlo_110 : ((4000000 * (cN + 1) + 2 * cN + 160000 : ℕ) : ℝ) ≤ c := by
    exact_mod_cast (by omega : 4000000 * (cN + 1) + 2 * cN + 160000 ≤ c)
  push_cast at hlo_110
  have h_loc_5104 : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
  rcases h_mem_2233 with first_period_eq | ⟨hM1, h_arg_5601, hTm⟩
  · have dimension_eq_1 : F ^ 2 ≤ 0 := by rw [h_loc_25100]; rw [first_period_eq] at h_loc_4796; linarith
    have h_loc_4150 : F = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm dimension_eq_1 (sq_nonneg F))
    have h_loc_24984 : (Fintype.card Pl : ℝ) = 0 := le_antisymm (hPl.trans first_period_eq.le) (Nat.cast_nonneg _)
    have h_le_4414 : stage_measure_bound sc.n st ≤ 0 := by rw [first_period_eq] at hsq; linarith
    have h_le_7742 : 0 ≤ 2 * aggregate_weight e sc.n st / (k * σ') := div_nonneg (by linarith) (by positivity)
    have number_field_polynomial_4 : E ≤ cN / √(σ' : ℝ) := by
      have h0 : (0 : ℝ) ^ 2 * ((m   : ℝ) + 1) + 1 = 1 := by ring
      rw [h_loc_18443, first_period_eq, h0, mul_one]
      exact div_le_div_of_nonneg_left h_loc_5104 (by linarith) h_loc_7589
    have h_loc_3579 : stage_measure_bound sc.n st - 2 * aggregate_weight e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m     * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ 0 := by
      have hz : 2 * (Fintype.card   Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 = 0 := by
        rw [h_loc_24984]; ring
      rw [hz, add_zero, sub_nonpos]
      exact h_le_4414.trans h_le_7742
    have hfin := RealBlockForm.quadratic_estimate_of_zero    (x := isi_100 definable_exists_of_reindexing) (y := isi_100 derivation_expansion_with_integral_remainder) (E := E)
      (P₀ := stage_measure_bound sc.n st - 2 *  aggregate_weight e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m     * hi ^ 2 * Real.log 2 / (k * σ') ^ 2)
      (M := Fintype.card σ) (F :=   F) (t := σ') (T := sc.T)
      (ε := (sc.T ^ (2 * c₁ + 60))⁻¹) (c₁ := c₁) (c₂ := 2 * c₁ + 60)
      polynomial_relation_iff le_rfl rfl mem_base_of_mem_dvr_localizations (matrix_norm_nonneg _) (matrix_norm_nonneg _) first_period_eq h_loc_4150 h_loc_3579 h_loc_1940
      (by linarith [hy1]) (by linarith [h_loc_16003, hK'])
    have h2 : (2 * cN + 160000 :    ℝ) / √(σ' : ℝ) ≤ c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      have h0 : (0 : ℝ) ^ 2 * Θ     + 1 = 1 := by ring
      rw [first_period_eq, h0, mul_one]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h3 : (2 * cN + 160000 :    ℝ) / √(σ' : ℝ) = 2 * (cN / √(σ' : ℝ)) + 160000 / √(σ' : ℝ) := by ring
    linarith [hfin, h1, number_field_polynomial_4, h2, h3]
  · obtain ⟨α₀⟩ : Nonempty σ :=
      Fintype.card_pos_iff.1 (by exact_mod_cast (by linarith : (0 : ℝ) < Fintype.card σ))
    have hN1 : (1 : ℝ) ≤ N α₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α₀))
    have adj_101 : (0 : ℝ) < sc.T := by linarith
    have h_le_7864 : sc.T ^ c ≤ (Q α₀ : ℝ) :=
      le_trans (le_mul_of_one_le_left (pow_nonneg adj_101.le _) hN1) (hC.hundred_le_Q α₀)
    have h_loc_3903 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) polynomial_relation_iff
    have h_loc_332 : (c : ℝ) * Real.log sc.T ≤ Real.log (Q α₀) := by
      rw [← Real.log_pow]; exact Real.log_le_log (pow_pos adj_101 _) h_le_7864
    have h_loc_6340 : (c : ℝ) ≤ sc.T / 69 := by
      have h1 := hC.pointwise_pos α₀
      have h2 : (c : ℝ) * 0.69 ≤ (c : ℝ) * Real.log sc.T :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith
    have h_loc_4114 : (cN : ℝ) ≤ sc.T / 69 := le_trans (by exact_mod_cast hle_103) h_loc_6340
    have h_le_7479 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    have h_loc_15326 : (m : ℝ) + 1 ≤ sc.T := by linarith
    have h_le_3767 : 0 ≤ Θ := by linarith
    have h_ne_zero_861 : 0 ≤ (Fintype.card σ : ℝ) ^ 2 * Θ + 1 := by
      have := mul_nonneg (sq_nonneg (Fintype.card σ : ℝ)) h_le_3767
      linarith
    have h_loc_5268 : (Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1 ≤ 2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) := by
      have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Fintype.card σ : ℝ))
      linarith
    have double_block_equiv_1 : E ≤ 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      rw [h_loc_18443]
      calc (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) / σ'
          ≤ (cN : ℝ) * (2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / σ' := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left h_loc_5268 h_loc_5104
        _ ≤ (cN : ℝ) * (2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) :=
            div_le_div_of_nonneg_left (mul_nonneg h_loc_5104 (by linarith)) (by linarith) h_loc_7589
        _ = 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by ring
    have specialize_rename_eq_aeval : E ≤ 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) :=
      double_block_equiv_1.trans (div_le_self (mul_nonneg (mul_nonneg (by norm_num) h_loc_5104) h_ne_zero_861) h_loc_12910)
    obtain ⟨hA1, coordinate_polynomial_5, dimension_eq, h_le_5388, hyA, hyT⟩ := FiniteMeasureChoice.quadratic_error_absorption (y2 := isi_100 derivation_expansion_with_integral_remainder ^ 2 - E) h_le_7479 hPl hm0
      polynomial_relation_iff h_loc_11725 congruent_one_pow hF0 hsq (by linarith [hy2]) (h_loc_25100 ▸ h_loc_4796) (h_loc_25100 ▸ h_loc_15213) (Or.inr ⟨hM1, h_arg_5601, hTm⟩)
    have h_le_4120 : E ≤ sc.T ^ 4 / 23 := by
      have h_loc_10984 : (Fintype.card σ : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ h_le_7479 h_loc_11725 2
      have h_le_4595 : (Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1 ≤ sc.T ^ 2 * sc.T + 1 := by
        have := mul_le_mul h_loc_10984 h_loc_15326 (by positivity) (by positivity)
        linarith
      have submodule_criterion_eq : E ≤ (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) := by
        rw [h_loc_18443]; exact div_le_self (by positivity) mem_base_of_mem_dvr_localizations
      have h5 := mul_le_mul h_loc_4114 h_le_4595 (by positivity) (by linarith)
      have integral_base_eq : sc.T ^ 1 ≤ sc.T ^ 4 := pow_le_pow_right₀ h_le_8034 (by norm_num)
      rw [pow_one] at integral_base_eq
      linarith [pow_nonneg adj_101.le 4]
    have h_le_2259 : isi_100 derivation_expansion_with_integral_remainder ≤ sc.T ^ 2 := by
      have h_le_3210 : (4 : ℝ) ≤ sc.T ^ 2 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ sc.T ^ 2 := pow_le_pow_left₀ (by norm_num) polynomial_relation_iff 2
      have h_loc_10516 := mul_le_mul_of_nonneg_right h_le_3210 (sq_nonneg sc.T)
      have h4 : isi_100 derivation_expansion_with_integral_remainder ^ 2 ≤ (sc.T ^ 2) ^ 2 := by linarith [hyT, h_le_4120]
      exact (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (by positivity) two_ne_zero).1 h4
    have hK1 : (1 : ℝ) ≤ (cN : ℝ) + 1 := by linarith
    have h_loc_18478 : (Fintype.card σ : ℝ) ^ 2 * Θ + 1 ≤ ((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) :=
      le_mul_of_one_le_left h_ne_zero_861 hK1
    have hfin := RealBlockForm.quadratic_parameter_estimate (x := isi_100 definable_exists_of_reindexing) (y := isi_100 derivation_expansion_with_integral_remainder)
      (P₀ := stage_measure_bound sc.n st - 2 * aggregate_weight e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 + E)
      (A := ((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) (F := F) (M := Fintype.card σ)
      (t := σ') (T := sc.T) (ε := (sc.T ^ (2 * c₁ + 60))⁻¹) (c₁ := c₁) (c₂ := 2 * c₁ + 60)
      polynomial_relation_iff le_rfl rfl mem_base_of_mem_dvr_localizations h_le_7479 hF0 (matrix_norm_nonneg _) (matrix_norm_nonneg _) (by linarith) (by linarith) (by linarith) h_le_5388
      (by linarith [hy1]) (by linarith [hyA, specialize_rename_eq_aeval, mul_nonneg h_loc_5104 h_ne_zero_861]) h_le_2259 (by linarith [h_loc_16003, hK'])
    have h2 : (4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) ≤
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      have := mul_le_mul_of_nonneg_right (show 4000000 * ((cN : ℝ) + 1) + 2 * cN ≤ c by linarith) h_ne_zero_861
      linarith
    have h3 : (4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) =
        4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by ring
    linarith [hfin, h1, double_block_equiv_1, h2, h3]

end ExtendedRiemannHypothesis_1.BlockNormalForm
