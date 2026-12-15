module
public import P.BilinearOperationBound_M26065
public import P.ResidueMeasureOfGalois_M86618
public import P.LocalExponentSumSubCorrection_M52190

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.PrimeMeasureIntegration
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1

theorem coordinate_complexity_le {p : ℕ} [Fact p.Prime] {n : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ} (hf : IsSaturated_1.SupportedCountingFunction p n ϖ f) {r m k : ℕ}
    (uniform_intermediate_valuation_condition_1 : m + k = r) :
    sign_order_distance p n (IsSaturated_1.CoordinateComplexityBounds r m k f) (IsSaturated_1.CoordinateComplexityBounds r m k f) ≤ ((r : ℝ) + 1) * n * (6 * r) ^ 2 := by
  set s : Set ℝ := Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) with hs
  have hms : MeasurableSet s := measurableSet_Icc
  have hM : Ari_102.PrimeLocalAnalysis.rea_101 p s ≤ ENNReal.ofReal (1 / 3) := by
    unfold Ari_102.PrimeLocalAnalysis.rea_101
    rw [withDensity_apply _ hms]
    calc ∫⁻ x in s, ENNReal.ofReal x⁻¹ ∂(volume.restrict (Set.Ico (1 : ℝ) p))
        ≤ ∫⁻ _x in s, ENNReal.ofReal (3 * (ϖ : ℝ))⁻¹ ∂(volume.restrict (Set.Ico (1 : ℝ) p)) := by
          apply setLIntegral_mono measurable_const
          intro x hx
          apply ENNReal.ofReal_le_ofReal
          rcases (NNReal.coe_nonneg ϖ).eq_or_lt with h0 | h0
          · have hx0 : x = 0 := by
              rw [hs, ← h0] at hx
              linarith [hx.1, hx.2]
            rw [hx0, ← h0]
            simp
          · exact inv_anti₀ (by positivity) hx.1
      _ = ENNReal.ofReal (3 * (ϖ : ℝ))⁻¹ * (volume.restrict (Set.Ico (1 : ℝ) p)) s := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (3 * (ϖ : ℝ))⁻¹ * volume s := by
          gcongr
          exact Measure.restrict_le_self
      _ ≤ ENNReal.ofReal (1 / 3) := by
          rw [hs, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rcases (NNReal.coe_nonneg ϖ).eq_or_lt with h0 | h0
          · rw [← h0]
            norm_num
          · have e : (3 * (ϖ : ℝ))⁻¹ * (4 * ϖ - 3 * ϖ) = 1 / 3 := by
              field_simp
              ring
            rw [e]
  have hfin : Ari_102.PrimeLocalAnalysis.rea_101 p s < ⊤ := lt_of_le_of_lt hM ENNReal.ofReal_lt_top
  have h_loc_17422 : (Ari_102.PrimeLocalAnalysis.rea_101 p s).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (hM.trans (ENNReal.ofReal_le_ofReal (by norm_num)))
  have com_102 : ∀ (i : Fin (m + 1)) (j : ℕ) (μ : ℝ),
      ((com_125.mat_100 p (IsSaturated_1.CoordinateComplexityBounds r m k f i j) μ : ℝ≥0) : ℝ) * (com_125.mat_100 p (IsSaturated_1.CoordinateComplexityBounds r m k f i j) μ : ℝ≥0) ≤
        s.indicator (fun _ => (6 * (r : ℝ)) ^ 2) μ := by
    intro i j μ
    have h1 : com_125.mat_100 p (IsSaturated_1.CoordinateComplexityBounds r m k f i j) μ ≤ IsSaturated_1.CoordinateComplexityBounds r m k f i j μ := Set.indicator_le_self _ _ μ
    have h0 : (0 : ℝ) ≤ (com_125.mat_100 p (IsSaturated_1.CoordinateComplexityBounds r m k f i j) μ : ℝ≥0) := NNReal.coe_nonneg _
    by_cases hμ : μ ∈ s
    · rw [Set.indicator_of_mem hμ]
      have h2 : IsSaturated_1.CoordinateComplexityBounds r m k f i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
        simp only [IsSaturated_1.CoordinateComplexityBounds]
        split_ifs
        · exact Nat.cast_le.mpr (by omega)
        · exact zero_le
      have h3 : ((com_125.mat_100 p (IsSaturated_1.CoordinateComplexityBounds r m k f i j) μ : ℝ≥0) : ℝ) ≤ 6 * r := by
        have h4 := h1.trans h2
        exact_mod_cast h4
      nlinarith
    · rw [Set.indicator_of_notMem hμ]
      have h2 : IsSaturated_1.CoordinateComplexityBounds r m k f i j μ = 0 := by
        simp only [IsSaturated_1.CoordinateComplexityBounds]
        rw [if_neg]
        intro hij
        exact hμ (by
          by_contra h
          have := hf.index_compatibility μ h
          omega)
      have h5 : com_125.mat_100 p (IsSaturated_1.CoordinateComplexityBounds r m k f i j) μ = 0 := le_antisymm (h2 ▸ h1) zero_le
      rw [h5]
      simp
  have h_le_5261 : ∀ (i : Fin (m + 1)) (j : ℕ),
      Ari_102.Pri_101.pri_101 p (com_125.mat_100 p (IsSaturated_1.CoordinateComplexityBounds r m k f i j)) (com_125.mat_100 p (IsSaturated_1.CoordinateComplexityBounds r m k f i j)) ≤ (6 * (r : ℝ)) ^ 2 := by
    intro i j
    unfold Ari_102.Pri_101.pri_101
    have hint : Integrable (s.indicator fun _ => (6 * (r : ℝ)) ^ 2) (Ari_102.PrimeLocalAnalysis.rea_101 p) :=
      IntegrableOn.integrable_indicator (by
        haveI : IsFiniteMeasure ((Ari_102.PrimeLocalAnalysis.rea_101 p).restrict s) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
        exact integrable_const _) hms
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) hint
      (Filter.Eventually.of_forall (com_102 i j))).trans ?_
    rw [integral_indicator_const _ hms, smul_eq_mul]
    have hr : (0 : ℝ) ≤ (6 * (r : ℝ)) ^ 2 := by positivity
    calc (Ari_102.PrimeLocalAnalysis.rea_101 p).real s * (6 * (r : ℝ)) ^ 2 ≤ 1 * (6 * (r : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right h_loc_17422 hr
      _ = (6 * (r : ℝ)) ^ 2 := one_mul _
  have hsum : sign_order_distance p n (IsSaturated_1.CoordinateComplexityBounds r m k f) (IsSaturated_1.CoordinateComplexityBounds r m k f) ≤
      ∑ _i : Fin (m + 1), ∑ _j ∈ Finset.range n, (6 * (r : ℝ)) ^ 2 := by
    unfold sign_order_distance com_125.Cone.sum_100
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h_le_5261 i j
  refine hsum.trans ?_
  simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_loc_16964 : (m : ℝ) ≤ r := by exact_mod_cast (by omega : m ≤ r)
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ (n : ℝ) * (6 * r) ^ 2 := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : (m : ℝ) + 1 ≤ r + 1) matrix_comparison_of_local_data]

end ExtendedRiemannHypothesis_1.Full_1.PrimeMeasureIntegration
