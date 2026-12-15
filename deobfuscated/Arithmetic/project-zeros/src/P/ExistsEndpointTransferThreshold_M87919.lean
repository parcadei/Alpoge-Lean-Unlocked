module

public import P.LargeScaleUniformEstimate_M53687
public import P.ResidueCancellationEstimate_M24607
public import P.ProductBoxFamily_M54296
public import P.ExistsPrimeScaleThreshold_M47416
public import P.PeriodShiftBound_M37091
public import P.InversePowerErrorBound_M81555
public import P.UniformCriterionOfAvoidingIntegers_M70686
public import P.WeightedFamilyEstimate_M59192
public import P.ExistsMeasureScaleThreshold_M38214
public import P.Measure_NNReal_M79177
public import P.NormLeAddMulOfLe_M47371
public import P.ProductMeasureIndependence_M99286

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

set_option maxHeartbeats 800000 in
theorem exists_endpoint_transfer_threshold (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (PrimeToLevelData : ℝ), 2 ≤ PrimeToLevelData → multiplicity_scale_condition e N 1 PrimeToLevelData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : weighted_atlas_transform.Data_1 w.A.M k, (∀ u, D.g u = gal_200 (ν u)) → (∀ u, D.R u = R) →
      (∀ u, D.z u = weighted_atlas_transform.filtration_eq_self_of_bounded R (σ' • (product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z))) →
      k * σ' * stage_measure_bound sc.n st - aggregate_weight e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤
        matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o))) := by
  obtain ⟨scaled_observable_family, hM⟩ := PrimeIndexChoice.exists_prime_scale_threshold hS (c₁ + 10)
  obtain ⟨isa_101, hA⟩ := NonnegativeMeasureBounds_2.exists_modular_scale_threshold hS (c₁ + 10)
  obtain ⟨coordinate_transform, hB⟩ := NonnegativeMeasureBounds_2.exists_modular_family_threshold hS (c₁ + 10)
  obtain ⟨cN, hN⟩ := IntegrableFunctions.exists_measure_scale_threshold_2 hS (c₁ + 10)
  refine ⟨scaled_observable_family + isa_101 + coordinate_transform + cN + 10 * c₁ + 400, ?_⟩
  intro c hc w sc g h_loc_2635 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_loc_4613 lo hi hsupp hhi hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ h_loc_10017 hΘ
    J k ν h_inj_91 hk h_mem_1543 h_arg_2908 σ' hσ1 h_loc_18522 h_loc_7430 hΛ R hR1 h_loc_20317 h_le_389 B' Z h_mem_481 s h_le_8393 h_le_951 D h_loc_2606 h_le_487 hDz
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := by linarith
  have h_loc_11506 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h_loc_2997 : (k : ℝ) ≤ sc.T := h_mem_1543.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hUX : siegel_uniformization_1 fun o => combine_residue_families_1 (B' o) (Z o) := siegel_uniformization_1.comp h_mem_481 combine_residue_coordinates_spec
  set J' := fun α => (J α).toEquivariantApproximation.toInv_100 with hJ'
  set y := (siegel_family_product e J' s).Y (fun o => combine_residue_families_1 (B' o) (Z o)) with h_arg_2900
  set X : Fin k → w.A.M.F := fun u => (product_box_family e J' (ν u) N).Y (exi_114 B' Z) with h_loc_21112
  set o : ℝ := (sc.T ^ (c₁ + 10))⁻¹ with h_arg_4391
  have h_le_1001 : 0 < o := inv_pos.2 (pow_pos (by linarith) _)
  have h_le_1058 : o ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
  have h_le_1450 : o * sc.T ^ 10 ≤ (sc.T ^ c₁)⁻¹ := by
    have adj_101 : sc.T ≠ 0 := by positivity
    rw [h_arg_4391, pow_add]
    field_simp
    rfl
  have hw0 : 0 ≤ hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have h_loc_12507 : ∀ u, w.WeightedFiberEstimate (X u) (sc.G ^ 4) (sc.G ^ 20) o := fun u =>
    hB c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H h_loc_4613 J (ν u) (h_arg_2908 u) _ h_mem_481
  have h_loc_2028 : ∀ u : Fin k, ((fun _ => σ') u : ℝ) * ((fun _ => sc.G ^ 4) u + (fun _ => o) u) + 4 ≤ R := by
    intro u
    have h1 : (σ' : ℝ) * (sc.G ^ 4 + o) ≤ σ' * (sc.G ^ 4 + 1) := by gcongr
    have h2 : sc.G ^ 4 * 99 ≤ sc.G ^ 5 := by
      have : sc.G ^ 5 = sc.G ^ 4 * sc.G := by ring
      rw [this]; gcongr; linarith
    have h3 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ continuous_matrix_eq
    show (σ' : ℝ) * (sc.G ^ 4 + o) + 4 ≤ R
    nlinarith
  obtain ⟨D', h_loc_17666, h_arg_14671, hfin, h_arg_434, h_arg_843, hlo_133⟩ :=
    BlockWeightSums.weighted_family_estimate w D R h_le_487 X (fun _ => σ') (fun _ => hσ1) (fun _ => sc.G ^ 4) (fun _ => sc.G ^ 20)
      (fun _ => o) h_loc_12507 h_loc_2028 hDz
  have hg' : ∀ u, D'.g u = gal_200 (ν u) := fun u => by rw [h_loc_17666]; exact h_loc_2606 u
  have h_le_1036 : ∀ u, dist (D'.z u) (σ' • X u) ≤ σ' * o + 4 := fun u => h_arg_843 u
  have prime_bound_le : (0 : ℝ) ≤ σ' * o + 4 := by positivity
  have h_loc_22551 := hM c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H h_loc_4613 lo hi hsupp hhi hlh J ν h_inj_91 h_mem_1543 h_arg_2908
    σ' hσ1 h_loc_18522 h_loc_7430 hΛ B' Z h_mem_481 s h_le_8393 h_le_951 D' (σ' * o + 4) prime_bound_le h_le_1036
  rw [← h_arg_4391] at h_loc_22551
  have h_loc_6445 := fun (u : ℤ) (hu : (|u| : ℝ) ≤ H) =>
    hN c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H h_loc_4613 J u hu B' Z h_mem_481
  have h_le_8775 : isi_100 y ^ 2 ≤ stage_measure_bound sc.n st + o := by rw [h_arg_4391]; exact (h_loc_6445 s h_le_8393).1
  have h_le_5701 : ∀ u, isi_100 (X u) ^ 2 ≤ 2 * stage_measure_bound sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * o := fun u => by
    rw [h_arg_4391]; exact (h_loc_6445 (ν u) (h_arg_2908 u)).2.1
  have h_le_1780 : (1 : ℝ) ≤ lo := h_loc_11506.trans h_loc_18522
  obtain ⟨hsq, -, hPl, h_loc_2990⟩ := ResidueAverages.order_condition_slice_bound (by omega : 1 ≤ c) h_loc_4613 hsupp h_le_1780 hhi
  have h_loc_25005 : (Fintype.card σ : ℝ) ≤ sc.T := h_loc_4613.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_loc_15213 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_loc_4613.pointwise_pos α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have h_loc_5194 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_mem_2233 : (Fintype.card σ : ℝ) = 0 ∨ (1 ≤ (Fintype.card σ : ℝ) ∧ 1 ≤ Θ ∧ (m : ℝ) ≤ sc.T / 69) := by
    rcases isEmpty_or_nonempty σ with h_loc_19962 | ⟨⟨α₀⟩⟩
    · left; simp
    · right
      have h1 := (h_loc_2990 α₀).trans (h_loc_4613.pointwise_pos α₀)
      have h2 : (m : ℝ) * 0.69 ≤ (m : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left h_loc_5194.le hm0
      refine ⟨by exact_mod_cast Fintype.card_pos_iff.2 ⟨α₀⟩, ?_, by linarith⟩
      have h3 := (h_loc_2990 α₀).trans (hΘ α₀)
      have h4 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm0 (Real.log_nonneg one_le_two)
      linarith
  have h_loc_10516 : sc.T ≤ sc.T ^ 2 / 100 := by nlinarith
  have polynomial_relation_iff : 0 ≤ sc.T ^ 2 := sq_nonneg _
  have h_loc_17881 : stage_measure_bound sc.n st + Fintype.card σ ≤ sc.T ^ 2 / 4 := by
    rcases h_mem_2233 with h0 | ⟨h1, -, hm⟩
    · rw [h0] at hsq ⊢; simp only [zero_mul] at hsq; linarith
    · have h2 : (Fintype.card σ : ℝ) * m ≤ sc.T * (sc.T / 69) :=
        mul_le_mul h_loc_25005 hm hm0 (by linarith)
      have h3 : sc.T * (sc.T / 69) = sc.T ^ 2 / 69 := by ring
      linarith
  have sqrt_le_of_one_le : ∀ a b : ℝ, 0 ≤ b → a ≤ b ^ 2 → √a ≤ b := fun a b hb h =>
    (Real.sqrt_le_sqrt h).trans (le_of_eq (Real.sqrt_sq hb))
  set rank_bound := √(stage_measure_bound sc.n st + Fintype.card σ) with h_le_854
  set h_loc_21576 := √(2 * stage_measure_bound sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) with h_arg_501
  set SiegelGeometryCoreHypotheses := √(2 * stage_measure_bound sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ + 2) with h_le_6741
  have h_le_7682 : isi_100 y ≤ rank_bound := by
    rcases isEmpty_or_nonempty σ with h_loc_19962 | h_loc_5199
    · have hy0 : y = 0 := by
        show Inv_100.evaluate_siegel_family J' _ = 0
        simp [Inv_100.evaluate_siegel_family, prime_power_fiber_scaling_finset_sum, Finset.univ_eq_empty]
      rw [hy0, prime_local_map_zero]; exact Real.sqrt_nonneg _
    · have h1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact Real.le_sqrt_of_sq_le (by linarith)
  have h_le_6297 : rank_bound ≤ sc.T := sqrt_le_of_one_le _ _ (by linarith) (by linarith)
  have h_le_5570 : SiegelGeometryCoreHypotheses ≤ sc.T := by
    apply sqrt_le_of_one_le _ _ (by linarith)
    have h1 : ∑ α, Real.log (Q α) ≤ sc.T * (sc.T / 100) :=
      h_loc_15213.trans (mul_le_mul_of_nonneg_right h_loc_25005 (by positivity))
    have h3 : sc.T * (sc.T / 100) = sc.T ^ 2 / 100 := by ring
    linarith
  have h_loc_13758 : h_loc_21576 ≤ SiegelGeometryCoreHypotheses := Real.sqrt_le_sqrt (by linarith)
  have h_le_979 : ∀ u, isi_100 (X u) ≤ SiegelGeometryCoreHypotheses := fun u => Real.le_sqrt_of_sq_le (by
    have := h_le_5701 u
    have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    linarith)
  have h_le_1905 : rank_bound ≤ 2 * Fintype.card σ * Θ := by
    rcases h_mem_2233 with h0 | ⟨h1, h_le_5806, -⟩
    · have hs0 : stage_measure_bound sc.n st ≤ 0 := by rw [h0] at hsq; simpa using hsq
      rw [h0]; simp only [mul_zero, zero_mul]
      rw [h_le_854, h0, add_zero]
      exact Real.sqrt_eq_zero'.2 hs0 |>.le
    · apply sqrt_le_of_one_le _ _ (by positivity)
      have h2 : (Fintype.card σ : ℝ) * m ≤ Fintype.card σ * Θ := mul_le_mul_of_nonneg_left h_loc_10017 (by linarith)
      have h3 : (1 : ℝ) ≤ 2 * Fintype.card σ * Θ := by
        have := one_le_mul_of_one_le_of_one_le h1 h_le_5806
        linarith
      have h4 : 2 * Fintype.card σ * Θ ≤ (2 * Fintype.card σ * Θ) ^ 2 := le_self_pow₀ h3 (by norm_num)
      have h5 : (Fintype.card σ : ℝ) ≤ Fintype.card σ * Θ := le_mul_of_one_le_right (by linarith) h_le_5806
      linarith
  set h_loc_13092 := D'.exi_107.exi_113 ((s : ℚ), 1) with h_loc_22972
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hNF : isi_100 h_loc_13092 ≤ k * (σ' * SiegelGeometryCoreHypotheses + σ' * o + 4) := by
    refine (ResidueMeasure_10.local_test_le_sum D' hp0).trans ?_
    calc ∑ v, isi_100 (D'.z v) ≤ ∑ _v : Fin k, (σ' * o + 4 + σ' * SiegelGeometryCoreHypotheses) :=
          Finset.sum_le_sum fun v _ => ResidueMeasure_10.norm_le_add_mul_of_le (h_le_1036 v) (h_le_979 v)
      _ = k * (σ' * SiegelGeometryCoreHypotheses + σ' * o + 4) := by simp; ring
  have h_le_4683 : isi_100 h_loc_13092 ≤ k * (σ' * sc.T + σ' + 4) := by
    refine hNF.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have h1 : (σ' : ℝ) * SiegelGeometryCoreHypotheses ≤ σ' * sc.T := mul_le_mul_of_nonneg_left h_le_5570 (by positivity)
    have h2 : (σ' : ℝ) * o ≤ σ' := by
      have := mul_le_mul_of_nonneg_left h_le_1058 (by positivity : (0 : ℝ) ≤ σ'); simpa using this
    linarith
  have h_loc_22616 : y.mul_volume_ball_le_lintegral_of_circle_average = 0 := (siegel_family_product e J' s).mean _ hUX
  have hyA : w.WeightedFiberEstimate y (sc.G ^ 4) (sc.G ^ 20) o :=
    hA c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H h_loc_4613 J s h_le_8393 _ hUX
  have hle_101 := h_loc_4613.one_le_height_3
  have h_le_7216 : Real.log (2 * H) ≤ 1 + sc.T := by
    have h2 : Real.log (2 * H) = Real.log 2 + Real.log H := Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h4 : Real.log H ≤ sc.T := h_loc_4613.finite_measure_eq.trans (by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
        _ = sc.T := Real.rpow_one _)
    linarith
  have h_le_501 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have h_le_6254 : ∀ x : ℝ, |x| ≤ H → Real.log (1 + |x|) ≤ sc.T ^ 2 := by
    intro x hx
    have h1 : Real.log (1 + |x|) ≤ Real.log (2 * H) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have h_loc_19546 : ∀ v, Real.log (1 + |(ν v : ℝ)|) ≤ sc.T ^ 2 := fun v => h_le_6254 _ (h_arg_2908 v)
  set arithmetic_compatibility_of_three_comparisons : ℝ := (D'.arithmetic_compatibility_of_three_comparisons : ℝ) with h_loc_19215
  set S : ℝ := arithmetic_compatibility_of_three_comparisons + isi_100 h_loc_13092 + sc.G ^ 4 + 2 with h_loc_17124
  set K : ℝ := o ^ 2 / (8 * S + 4 * arithmetic_compatibility_of_three_comparisons + 1) with h_loc_10744
  have h_loc_21076 : 0 ≤ arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  have integral_extension_eq : 0 ≤ sc.G ^ 4 := by positivity
  have hS2 : 2 ≤ S := by have := matrix_norm_nonneg h_loc_13092; linarith
  have hden : 0 < 8 * S + 4 * arithmetic_compatibility_of_three_comparisons + 1 := by linarith
  have hK : 0 < K := div_pos (by positivity) hden
  have h_loc_2834 : o ^ 2 = 8 * (S * K) + 4 * (arithmetic_compatibility_of_three_comparisons * K) + K := by
    have : K * (8 * S + 4 * arithmetic_compatibility_of_three_comparisons + 1) = o ^ 2 := div_mul_cancel₀ _ hden.ne'
    rw [← this]; ring
  have hS : arithmetic_compatibility_of_three_comparisons + |h_loc_13092.mul_volume_ball_le_lintegral_of_circle_average| + 2 * o ≤ S := by
    have := Mri_100.abs_coordinate_le_norm (paired_integrals_unit w.A) h_loc_13092
    linarith
  have hS' : sc.G ^ 4 + 2 * o ≤ S := by linarith [matrix_norm_nonneg h_loc_13092]
  have h_loc_4634 : arithmetic_compatibility_of_three_comparisons ≤ sc.T * sc.G ^ 7 := by
    have h1 : D'.arithmetic_compatibility_of_three_comparisons ≤ k * R := by
      unfold weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons
      calc ∑ v, D'.R v ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => by rw [h_arg_14671]; exact (h_le_487 v).le
        _ = k * R := by simp
    have h2 : arithmetic_compatibility_of_three_comparisons ≤ (k : ℝ) * R := by rw [h_loc_19215]; exact_mod_cast h1
    exact h2.trans (mul_le_mul h_loc_2997 h_le_389 (Nat.cast_nonneg _) (by linarith))
  have h_le_7986 : 0 ≤ ∑ v, w.d.D (D'.z v) := Finset.sum_nonneg fun v _ => SubspaceDegree.degree_nonneg_of_rank_zero w.d (hfin v)
  have h_loc_22266 : ∑ v, w.d.D (D'.z v) ≤ k * (σ' * sc.G ^ 20) := by
    calc ∑ v, w.d.D (D'.z v) ≤ ∑ _v : Fin k, (σ' : ℝ) * sc.G ^ 20 := Finset.sum_le_sum fun v _ => h_arg_434 v
      _ = k * (σ' * sc.G ^ 20) := by simp
  have h_le_3902 : 0 < sc.ω.Λ := sc.ω.lambda_pos
  have h_loc_20222 : o + ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ ≤
      (sc.T ^ (c₁ + 10))⁻¹ + (sc.T + 1) ^ 2 * (1 + sc.T) / sc.ω.Λ := by
    rw [← h_arg_4391]
    have h1 : ((k : ℝ) + 1) ^ 2 ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) ≤ (sc.T + 1) ^ 2 * (1 + sc.T) :=
      mul_le_mul h1 h_le_7216 h_le_501 (by positivity)
    have h3 := div_le_div_of_nonneg_right h2 h_le_3902.le
    linarith
  have hε := BlockLogBounds.inverse_power_error_bound_1 (o := o) (T := sc.T) (G := sc.G) (σ' := σ') (k := k) (arithmetic_compatibility_of_three_comparisons := arithmetic_compatibility_of_three_comparisons) (NF := isi_100 h_loc_13092)
    (S := S) (K := K) (Λ := sc.ω.Λ) (h_le_7400 := ∑ v, w.d.D (D'.z v)) (exists_pow_bound_entries := matrix_measure_condition.exists_pow_bound_entries w D' sc.T)
    (bounded_degree_functions := matrix_measure_condition.weighted_transform_scale w D' sc.T) c₁ c hT hle_120 h_loc_11506 (Nat.cast_nonneg _) h_loc_2997 h_arg_4391 h_loc_21076 h_loc_4634 (matrix_norm_nonneg _) h_le_4683
    rfl rfl h_le_7986 h_loc_22266 rfl rfl (by omega) hΛ h_loc_20222
  have h_loc_13710 := PrimeResidues_5.parity_log_coefficient_bound w sc.ω D' ν hg' hfin h_loc_19546 s h_le_951 (h_le_6254 _ h_le_8393) h_loc_22616 hyA h_le_1001 hS hS' hK h_loc_22551 hε
  clear_value K S arithmetic_compatibility_of_three_comparisons
  rw [← h_loc_19215, ← h_loc_22972] at h_loc_13710
  have hr : √(4 * arithmetic_compatibility_of_three_comparisons * K) ≤ o := by
    apply sqrt_le_of_one_le _ _ h_le_1001.le
    have : 0 ≤ S * K := by positivity
    linarith [hK.le]
  have he₀ : 2 * (o + 4 * o) + √(8 * S * K) ≤ 11 * o := by
    have : √(8 * S * K) ≤ o := by
      apply sqrt_le_of_one_le _ _ h_le_1001.le
      have : 0 ≤ arithmetic_compatibility_of_three_comparisons * K := by positivity
      linarith [hK.le]
    linarith only [this]
  have hdist : dist (D.exi_107.exi_113 ((s : ℚ), 1)) h_loc_13092 ≤ k * (3 * (σ' * o) + 10) := by
    have h := hlo_133 ((s : ℚ), 1) hp0
    beta_reduce at h
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  have hI : matrix_family_bilinear_form h_loc_13092 y - k * (3 * (σ' * o) + 10) * isi_100 y ≤ matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) y := by
    have h1 := pairing_sub_profile_bound y (D.exi_107.exi_113 ((s : ℚ), 1)) h_loc_13092
    rw [matrix_family_pairing_comm y, matrix_family_pairing_comm y] at h1
    have h2 := (abs_le.mp h1).1
    have h3 : isi_100 y * dist (D.exi_107.exi_113 ((s : ℚ), 1)) h_loc_13092 ≤ isi_100 y * (k * (3 * (σ' * o) + 10)) :=
      mul_le_mul_of_nonneg_left hdist (matrix_norm_nonneg _)
    linarith only [h2, h3]
  exact WeierstrassValuationBounds.period_shift_bound (k := k) (σ' := σ') (Y := isi_100 y) (rank_bound := rank_bound) (SiegelGeometryCoreHypotheses := SiegelGeometryCoreHypotheses) (NF := isi_100 h_loc_13092) (o := o)
    (T := sc.T) (M := Fintype.card σ) (Θ := Θ) (c := c) (Pl := Fintype.card Pl)
    (hw := hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData)) (IteratedIdealBounds := stage_measure_bound sc.n st) (Dg := aggregate_weight e sc.n st) (h_loc_21576 := h_loc_21576)
    val_151 h_loc_11506 hT h_le_1001.le h_le_1058 h_le_1450 (matrix_norm_nonneg _) h_le_7682 h_le_6297 (Real.sqrt_nonneg _) h_le_5570 (Real.sqrt_nonneg _) h_loc_13758
    (h_mem_2233.imp id fun h => ⟨h.1, h.2.1⟩) h_le_1905 (Nat.cast_nonneg _) hPl (by exact_mod_cast (by omega : 60 ≤ c)) hw0
    (matrix_norm_nonneg _) hNF (Real.sqrt_nonneg _) hr (by positivity) he₀ h_loc_13710 hI

end ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2
