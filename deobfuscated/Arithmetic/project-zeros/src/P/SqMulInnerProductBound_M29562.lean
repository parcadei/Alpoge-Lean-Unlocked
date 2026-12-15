module
public import P.PrimeWeightBoundOfInterlacing_M35826

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.BlockNormalForm.LogIntegrability
open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem sq_mul_inner_product_bound {a c : ℕ → ℝ → ℝ≥0} (hca : ∀ m, ∀ μ ∈ ima_100 p, c m μ ≤ a m μ) {lo hi : ℝ≥0} (hlo : 1 ≤ lo)
    (hhi : (hi : ℝ) ≤ 19 / 10 * lo) (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 * sum_100 p n (combined_scale_bound k a c) (combined_scale_bound k a c) ≤ n * hi ^ 2 * Real.log 2 := by
  haveI : IsFiniteMeasure (rea_101 p) := Ari_102.Pri_101.OrthogonalIdempotentDecomposition_1.is_finite_measure_real_line
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
  have hle_130 : (0 : ℝ) < lo := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hlo)
  have h_le_1780 : (1 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hm : rea_101 p (Set.Icc (lo : ℝ) hi) ≤ ENNReal.ofReal (Real.log 2) := by
    unfold rea_101
    rw [withDensity_apply _ measurableSet_Icc]
    have hint : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Icc (lo : ℝ) hi) :=
      (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (lo : ℝ) hi) =>
        (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc
    calc ∫⁻ μ in Set.Icc (lo : ℝ) hi, ENNReal.ofReal μ⁻¹ ∂volume.restrict (Set.Ico (1 : ℝ) p)
        ≤ ∫⁻ μ in Set.Icc (lo : ℝ) hi, ENNReal.ofReal μ⁻¹ :=
          lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self) le_rfl
      _ = ENNReal.ofReal (∫ μ in Set.Icc (lo : ℝ) hi, μ⁻¹) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint]
          refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
          exact inv_nonneg.2 (by linarith [hμ.1])
      _ ≤ ENNReal.ofReal (Real.log 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rcases le_or_gt (lo : ℝ) hi with hle | hlt
          · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
              integral_inv_of_pos hle_130 (by linarith)]
            refine Real.log_le_log (div_pos (by linarith) hle_130) ?_
            rw [div_le_iff₀ hle_130]
            linarith
          · rw [Set.Icc_eq_empty (not_le.2 hlt), Measure.restrict_empty, integral_zero_measure]
            exact Real.log_nonneg (by norm_num)
  have h_loc_16964 : (rea_101 p).real (Set.Icc (lo : ℝ) hi) ≤ Real.log 2 :=
    ENNReal.toReal_le_of_le_ofReal (Real.log_nonneg (by norm_num)) hm
  unfold sum_100
  rw [Finset.mul_sum]
  have hn : (n : ℝ) * hi ^ 2 * Real.log 2 = ∑ _i ∈ Finset.range n, ((hi : ℝ) ^ 2 * Real.log 2) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hn]
  refine Finset.sum_le_sum fun i _ => ?_
  set t := combined_scale_bound k a c i with ht
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ μ, (k : ℝ) ^ 2 * ((mat_100 p t μ : ℝ) * (mat_100 p t μ : ℝ)) ≤
      (Set.Icc (lo : ℝ) hi).indicator (fun _ => (hi : ℝ) ^ 2) μ := by
    intro μ
    have h_linIndep_14 : 0 ≤ (Set.Icc (lo : ℝ) hi).indicator (fun _ => (hi : ℝ) ^ 2) μ :=
      Set.indicator_nonneg (fun _ _ => sq_nonneg _) μ
    by_cases h_loc_18809 : μ ∈ ima_100 p
    · have hμ := com_125.Cone.PrimeLevelMeasure.pos_of_mem_parameter_set h_loc_18809
      have h_loc_11894 : mat_100 p t μ = t μ := Set.indicator_of_mem h_loc_18809 _
      rw [h_loc_11894]
      by_cases hac : a i μ = c i μ
      · have h0 : t μ = 0 := by simp only [ht, combined_scale_bound, hac, if_true]
        simp [h0, h_linIndep_14]
      · have h1 : (t μ : ℝ) = μ / k := by
          simp only [ht, combined_scale_bound, hac, if_false, NNReal.coe_div, NNReal.coe_natCast,
            Real.coe_toNNReal μ hμ.le]
        have ha0 : a i μ ≠ 0 := by
          intro h0
          have := hca i μ h_loc_18809
          rw [h0, nonpos_iff_eq_zero] at this
          exact hac (h0.trans this.symm)
        obtain ⟨hl, hh⟩ := hsupp i μ ha0
        rw [Set.indicator_of_mem (show μ ∈ Set.Icc (lo : ℝ) hi from ⟨hl, hh⟩), h1]
        have : (k : ℝ) ^ 2 * (μ / k * (μ / k)) = μ ^ 2 := by field_simp
        rw [this]
        exact pow_le_pow_left₀ hμ.le hh 2
    · have h_loc_11894 : mat_100 p t μ = 0 := Set.indicator_of_notMem h_loc_18809 _
      simp [h_loc_11894, h_linIndep_14]
  unfold pri_101
  rw [← integral_const_mul]
  calc ∫ μ, (k : ℝ) ^ 2 * ((mat_100 p t μ : ℝ) * (mat_100 p t μ : ℝ)) ∂rea_101 p
      ≤ ∫ μ, (Set.Icc (lo : ℝ) hi).indicator (fun _ => (hi : ℝ) ^ 2) μ ∂rea_101 p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
          ((integrable_const _).indicator measurableSet_Icc) (Filter.Eventually.of_forall exists_ad_nilpotent_eigenvector_of_row_pairings)
    _ = (rea_101 p).real (Set.Icc (lo : ℝ) hi) * (hi : ℝ) ^ 2 := by
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    _ ≤ (hi : ℝ) ^ 2 * Real.log 2 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h_loc_16964 (sq_nonneg _)

end ExtendedRiemannHypothesis_1.BlockNormalForm.LogIntegrability
