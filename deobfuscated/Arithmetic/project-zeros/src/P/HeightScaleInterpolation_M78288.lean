module
public import P.ProductBoxFamily_M54296
public import P.LargeScaleUniformEstimate_M53687
import P.ExistsRatOfHeightBound_M64312

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.NonnegativeMeasureBounds_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem height_scale_interpolation (w : com_125.FlatUltrafilterModel) {Γ Γ' : Type} (V : characteristic_locus → Γ) (V' : characteristic_locus → Γ') (hV : Loc V) (hV' : Loc V')
    (hind : Indep V V') {T G : ℝ} (hT : 100 ≤ T) (hG : T ^ 30 ≤ G) (hH : H V ≤ T ^ 2) (h_le_7456 : H V' ≤ T ^ 2)
    (lam : ℝ≥0) (homogeneous_pred : (lam : ℝ) ≤ G ^ 3) :
    lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction V ⊞₂ lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction V' = lam • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 V V') ∧
      w.WeightedFiberEstimate (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 V V')) (G / 2) (G ^ 20) (G ^ 4)⁻¹ := by
  have hP := independent_sum_and_orthogonality (W := w.A.toNormalizedMeasureAction) hind
  refine ⟨?_, ?_⟩
  · rw [hP.1, smul_metric_cone_box]
  · have adj_101 : (0 : ℝ) < T := by linarith
    have h_le_3817 : (100 : ℝ) ^ 14 ≤ T ^ 14 := pow_le_pow_left₀ (by norm_num) hT 14
    have h_loc_7889 : (100 : ℝ) ^ 14 * T ≤ T ^ 15 := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right h_le_3817 adj_101.le
    have h_le_3974 : T ^ 15 ≤ √G := by
      have h1 : √(T ^ 30) ≤ √G :=     Real.sqrt_le_sqrt hG
      have h2 : √(T ^ 30) = T ^ 15    := by
        rw [show T ^ 30 = (T ^ 15)    ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
      rw [h2] at h1; exact h1
    set s := √G with hs
    have hs0 : 0 < s := by nlinarith
    have hne_106 : 0 < G := by
      have := pow_pos adj_101 30; linarith
    have det_eq_weight_two_minor : s ^ 2 = G := Real.sq_sqrt hne_106.le
    have hTs : (100 : ℝ) ^ 14 * T     ≤ s := h_loc_7889.trans h_le_3974
    have hle_120 : 2 * T ≤ G := by nlinarith
    have hL : Loc (exi_114 V V') := Loc.exi_114 hV hV'
    have hHp : H (exi_114 V V') ≤ (2  * T) ^ 2 := by
      have := joint_entropy_le_add hV hV'; nlinarith
    have prime_bound_le : (0 : ℝ) < (G ^ 4)⁻¹ := by positivity
    have hδ1 : (G ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith))
    obtain ⟨y, hy, hd, -⟩ := exists_rat_of_height_bound  w.exists_bihomogeneous_coordinates hL (σ := 2 * T) (δ := (G ^ 4)⁻¹) (by linarith) prime_bound_le hδ1 hHp
    have exh_100 : Real.log (2 * T /  (G ^ 4)⁻¹) ≤ 10 * s := by
      rw [div_inv_eq_mul]
      have h1 : Real.log (2 * T *     G ^ 4) ≤ Real.log (G ^ 5) :=
        Real.log_le_log (by positivity) (by rw [pow_succ' G 4]; exact mul_le_mul_of_nonneg_right hle_120 (by positivity))
      have h2 : Real.log (G ^ 5) =    10 * Real.log s := by
        rw [← det_eq_weight_two_minor, ← pow_mul, Real.log_pow]; push_cast; ring
      have h3 : Real.log s ≤ s - 1    := Real.log_le_sub_one_of_pos hs0
      linarith
    have hR : 20 * (2 * T) * (1 +     Real.log (2 * T / (G ^ 4)⁻¹)) ≤ G / 2 := by
      have pol_110 : 0 ≤ 40 * T := by linarith
      have h1 : 20 * (2 * T) * (1     + Real.log (2 * T / (G ^ 4)⁻¹)) ≤ 40 * T * (1 + 10 * s) := by
        have := mul_le_mul_of_nonneg_left (add_le_add_left exh_100 1) pol_110
        linarith
      have hs1 : 1 ≤ s := by nlinarith
      have h2 : 40 * T * (1 + 10 *    s) ≤ s ^ 2 / 2 := by nlinarith
      linarith
    have hB : 2000 * (2 * T + 1) ≤    G ^ 20 := by
      have continuous_matrix_eq : 1 ≤ G := by nlinarith
      have : G ≤ G ^ 20 := le_self_pow₀ continuous_matrix_eq (by norm_num)
      nlinarith
    exact ⟨y, hy.mono hR hB, hd⟩

end ExtendedRiemannHypothesis_1.BlockNormalForm.NonnegativeMeasureBounds_2
