module
public import P.ResidueBoundOfDivisibility_M86838
public import P.SignOrderOfMeasurableDepth_M69373
public import P.UniformizationRowSum_M01645

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.IsSaturated_1

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

theorem supported_count_estimate_of_le_one (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D) (hW : com_125.pri_102) (hp : 7 ≤ p) {r n : ℕ} (hr : 1 ≤ r)
    (hpr : r < p) (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) {f : ℝ → ℕ} (hf : SupportedCountingFunction p n ϖ f) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1)
    (h_loc_6280 : ∀ k ≤ r, observable_family_close δ (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (finite_relation_data_of_height_bound r k (CoordinateComplexityBounds r (r - k) k f))) (exists_congruent_factor S n ϖ r 0 f))
    (h0 : ∀ E : characteristic_locus → Fin (r + 1) → ZMod (p ^ n), siegel_uniformization_1 E → isi_100 (exi_148 (exists_congruent_factor S n ϖ r 0 f E)) ≤ δ)
    {E : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    dist (exists_congruent_factor S n ϖ r 0 f E) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (WeightedColumnData r f) E) ≤
      100 * (r + 1) * (δ + √(δ * (r * isi_100 (witt_lift_matrix_condition W E) + r * √((r + 1) * n * Real.log p) + r + 1))) := by
  have hsq := ExtendedRiemannHypothesis_1.Full_1.supported_count_estimate S hW hp hr hpr hn hϖ hf hδ h_loc_6280 h0 hE
  have hhk : isi_100 (exists_congruent_factor S n ϖ r 0 f E) ≤ isi_100 (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (WeightedColumnData r f) E) +
      dist (exists_congruent_factor S n ϖ r 0 f E) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (WeightedColumnData r f) E) := by
    show dist (exists_congruent_factor S n ϖ r 0 f E) 0 ≤ dist (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (WeightedColumnData r f) E) 0 +
      dist (exists_congruent_factor S n ϖ r 0 f E) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (WeightedColumnData r f) E)
    linarith [dist_triangle (exists_congruent_factor S n ϖ r 0 f E) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (WeightedColumnData r f) E) 0]
  have h_le_5587 : isi_100 (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (WeightedColumnData r f) E) ≤ 6 * r * √((r + 1) * n * Real.log p) := by
    have h := com_125.Cone.uniform_family_integral_bound S (A := WeightedColumnData r f) (fun α => ExtendedRiemannHypothesis_1.IsSaturated_1.weighted_column_sign_order hf α)
      (ϱ := 6 * (r : ℝ≥0)) ?_ hE
    · simp only [Fintype.card_fin] at h
      push_cast at h
      exact h
    · intro α μ _
      simp only [WeightedColumnData]
      split_ifs
      · have abv_100 : 5 * r + (r - ((α : ℕ) + 0)) - ((α : ℕ) + 0 + 1 - f μ) ≤ 6 * r := by omega
        exact_mod_cast abv_100
      · positivity
  set d := dist (exists_congruent_factor S n ϖ r 0 f E) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (WeightedColumnData r f) E) with hd
  set M := isi_100 (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (WeightedColumnData r f) E) with hM
  set Mie_100 := isi_100 (witt_lift_matrix_condition W E) with hFn
  set R := √((r + 1) * n * Real.log p) with hR
  set G := (r : ℝ) * Mie_100 + r * R + r + 1 with hG
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_le_5144 : 0 ≤ Mie_100 := MetricCone.matrix_norm_nonneg _
  have hlo_118 : 0 ≤ R := Real.sqrt_nonneg _
  have has_matrix_derivative_at_ratio : 0 ≤ d := dist_nonneg
  have hne_106 : 0 ≤ G := by positivity
  have ha0 : 0 ≤ 10 * ((r : ℝ) + 1) * δ := by positivity
  set a := 10 * ((r : ℝ) + 1) * δ with ha
  set b := a * (10 * r * Mie_100 + 2 * M + (r + 1) * δ) with hb
  have h1 : d ^ 2 ≤ a * d + b := by
    have := mul_le_mul_of_nonneg_left hhk ha0
    nlinarith
  have hs : 10 * r * Mie_100 + 2 * M + (r + 1) * δ ≤ 12 * G := by
    have : ((r : ℝ) + 1) * δ ≤ (r : ℝ) + 1 := by nlinarith
    have : 10 * (r : ℝ) * Mie_100 ≤ 12 * (r * Mie_100) := by nlinarith [mul_nonneg hr0 h_le_5144]
    nlinarith [mul_nonneg hr0 hlo_118]
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := by
    have : 0 ≤ M := MetricCone.matrix_norm_nonneg _
    positivity
  have hq : d ≤ a + √b := by
    by_contra hc
    push_neg at hc
    have qua_113 := Real.sqrt_nonneg b
    have h_le_7863 := Real.sq_sqrt analytic_polynomial_condition_of_special_linear
    nlinarith [mul_pos (lt_of_le_of_lt (add_nonneg ha0 qua_113) hc) (sub_pos.2 hc),
      mul_nonneg qua_113 (sub_nonneg.2 (le_trans (le_add_of_nonneg_left ha0) hc.le))]
  have hb' : b ≤ (100 * ((r : ℝ) + 1)) ^ 2 * (δ * G) := by
    have e1 : b ≤ a * (12 * G) := mul_le_mul_of_nonneg_left hs ha0
    have e2 : 0 ≤ δ * G := mul_nonneg hδ hne_106
    have spe_100 : 120 * ((r : ℝ) + 1) ≤ (100 * ((r : ℝ) + 1)) ^ 2 := by nlinarith
    calc b ≤ a * (12 * G) := e1
      _ = 120 * ((r : ℝ) + 1) * (δ * G) := by rw [ha]; ring
      _ ≤ (100 * ((r : ℝ) + 1)) ^ 2 * (δ * G) := mul_le_mul_of_nonneg_right spe_100 e2
  have qua_113 : √b ≤ 100 * ((r : ℝ) + 1) * √(δ * G) := by
    calc √b ≤ √((100 * ((r : ℝ) + 1)) ^ 2 * (δ * G)) := Real.sqrt_le_sqrt hb'
      _ = 100 * ((r : ℝ) + 1) * √(δ * G) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have idempotent_1 : a ≤ 100 * ((r : ℝ) + 1) * δ := by rw [ha]; nlinarith
  calc d ≤ a + √b := hq
    _ ≤ 100 * ((r : ℝ) + 1) * δ + 100 * ((r : ℝ) + 1) * √(δ * G) := add_le_add idempotent_1 qua_113
    _ = 100 * (r + 1) * (δ + √(δ * (r * Mie_100 + r * R + r + 1))) := by rw [hG]; ring

end ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates
