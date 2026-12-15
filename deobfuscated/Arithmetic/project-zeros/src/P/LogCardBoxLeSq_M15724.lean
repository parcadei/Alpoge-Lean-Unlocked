module

public import P.LargeScaleUniformEstimate_M53687
public import P.ProductBoxFamily_M54296
public import P.ExistsGaloisScaleThreshold_M92625
public import P.ProductMeasureIndependence_M99286
public import P.NormLeAddMulOfLe_M47371
public import P.ScaledFiltrationErrorLeOne_M55287
import P.ExistsRatOfHeightBound_M64312

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem scale_product_estimate_1 {k K a ε σ' T e₀ M Θ c mem_succ_of_bounded_iteration h_loc_20774 δ₁ sM D : ℝ}
    (hk : 1 ≤ k) (hK0 : 0 ≤ K) (hK : K ≤ k + 1) (ha0 : 0 ≤ a) (h_loc_10277 : a ≤ T) (ha : a ≤ 2 * (sM * Θ))
    (hA1 : sM * Θ ≤ M * Θ ^ 2) (hA2 : sM * Θ ≤ sM * Θ ^ 2) (h_le_7902 : 0 ≤ M * Θ ^ 2) (h_arg_13495 : 0 ≤ sM * Θ ^ 2)
    (hc : 200 ≤ c) (hε0 : 0 ≤ ε) (congruent_one_pow : ε ≤ 1) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (he₀ : 0 ≤ e₀)
    (hD0 : 0 ≤ D) (h_loc_10976 : D ≤ T) (hnx : mem_succ_of_bounded_iteration ≤ a + ε) (hδ : δ₁ = 1 + D * σ' * ε)
    (h_loc_12245 : h_loc_20774 ≤ K * δ₁ + 3 * k * σ' * T) :
    mem_succ_of_bounded_iteration * (K * (δ₁ + 4) + 10 * K) + a * (K * (e₀ + 2)) + (h_loc_20774 + (K * (δ₁ + 4) + 10 * K)) * ε ≤
      c * Θ ^ 2 * (M * k + (k + 1) * e₀ * sM) / 2 + k * σ' * (3 * T ^ 2 * ε) := by
  subst hδ
  have matrix_comparison_of_local_data : 0 ≤ k := by linarith
  have h_le_6533 : 0 ≤ σ' := by linarith
  have adj_101 : 0 ≤ T := by linarith
  have hP : 0 ≤ k * σ' * ε := by positivity
  have hK2 : K ≤ 2 * k := by linarith
  have hW : 0 ≤ K * (1 + D * σ' * ε + 4) + 10 * K := by positivity
  have pair_eq_code_of_equality : mem_succ_of_bounded_iteration * (K * (1 + D * σ' * ε + 4) + 10 * K) ≤ (a + ε) * (K * (1 + D * σ' * ε + 4) + 10 * K) :=
    mul_le_mul_of_nonneg_right hnx hW
  have g1 : K * D * a ≤ 2 * k * T * T :=
    mul_le_mul (mul_le_mul hK2 h_loc_10976 hD0 (by positivity)) h_loc_10277 ha0 (by positivity)
  have f1 : K * D * a * (σ' * ε) ≤ 2 * k * T * T * (σ' * ε) := mul_le_mul_of_nonneg_right g1 (by positivity)
  have g2 : K * D ≤ 2 * k * T := mul_le_mul hK2 h_loc_10976 hD0 (by positivity)
  have h_loc_24544 : K * D * (σ' * ε) ≤ 2 * k * T * (σ' * ε) := mul_le_mul_of_nonneg_right g2 (by positivity)
  have f2 : K * D * (σ' * ε) * ε ≤ K * D * (σ' * ε) :=
    mul_le_of_le_one_right (by positivity) congruent_one_pow
  have map_ring_bifiltration_exp_mul_exp : K * ε ≤ 2 * k * σ' * ε := by
    have := mul_le_mul hK2 hσ (by norm_num) (by positivity)
    nlinarith
  have lie_bracket_matrix_intertwine : K * a ≤ 2 * k * (2 * (sM * Θ)) := mul_le_mul hK2 ha ha0 (by positivity)
  have bracket_eq_zero_of_fixed : K * e₀ * a ≤ (k + 1) * e₀ * (2 * (sM * Θ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hK he₀) ha ha0 (by positivity)
  have bracket_map_of_fixed_vector : k * (sM * Θ) ≤ k * (M * Θ ^ 2) := mul_le_mul_of_nonneg_left hA1 matrix_comparison_of_local_data
  have trace_matrix_mul_vec_eq_zero : (k + 1) * e₀ * (sM * Θ) ≤ (k + 1) * e₀ * (sM * Θ ^ 2) :=
    mul_le_mul_of_nonneg_left hA2 (by positivity)
  have measure_bound_at_eight : 200 * (k * (M * Θ ^ 2)) ≤ c * (k * (M * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have measure_condition_nine : 200 * ((k + 1) * e₀ * (sM * Θ ^ 2)) ≤ c * ((k + 1) * e₀ * (sM * Θ ^ 2)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have joint_observable_some_none : k * σ' * ε * (9 * T + 62) ≤ k * σ' * ε * T ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hP
  have h_loc_14114 : h_loc_20774 * ε ≤ (K * (1 + D * σ' * ε) + 3 * k * σ' * T) * ε := mul_le_mul_of_nonneg_right h_loc_12245 hε0
  have h_loc_22368 : K * D * (σ' * ε) * ε ≤ 2 * k * T * (σ' * ε) := f2.trans h_loc_24544
  have hX1 : 0 ≤ k * (M * Θ ^ 2) := mul_nonneg matrix_comparison_of_local_data h_le_7902
  have hX2 : 0 ≤ (k + 1) * e₀ * (sM * Θ ^ 2) := by positivity
  linarith [pair_eq_code_of_equality, f1, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, trace_matrix_mul_vec_eq_zero, measure_bound_at_eight, measure_condition_nine, joint_observable_some_none, h_loc_14114, h_loc_22368]

theorem bounded_filtration_fixed_smul {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] (y : Inv_100 w Γ) {t : ℝ≥0} (ht : 1 ≤ t) {R : ℕ} {o : ℝ}
    (hy : FiniteIndexData.wit_102 y ((R : ℝ) / t) o) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    dist (t • y.Y X) (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y.Y X)) ≤ 2 * (t * o) + 1 := by
  obtain ⟨u, hu, hd⟩ := hy X hX
  have exc_101 : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have trace_bound_of_entry_bounds : (0 : ℝ) < t := lt_of_lt_of_le one_pos (by exact_mod_cast ht)
  have hu' : filtration_level_condition (t • u) (R : ℝ) := by
    have := IndependentSumNormalForm.filtration_level_condition_smul hu exc_101
    rwa [mul_div_cancel₀ _ trace_bound_of_entry_bounds.ne'] at this
  have hd' : dist (t • y.Y X) (t • u) ≤ t * o := by
    rw [MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hd trace_bound_of_entry_bounds.le
  have h1 := IndependentSumNormalForm.dist_truncation_le_twice (x := t • y.Y X) hu'
  have h2 := IndependentSumNormalForm.dist_rounding_le_truncation_add_one R (t • y.Y X)
  linarith

theorem paired_valuation_matrix_bound {w : com_125.FlatUltrafilterModel} {Γ₁ Γ₂ : Type} {X₁ : characteristic_locus → Γ₁} {X₂ : characteristic_locus → Γ₂} (h1 : Loc X₁) (h2 : Loc X₂)
    {T δ : ℝ} (hT : 1 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hn1 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X₁) ≤ T)
    (hn2 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X₂) ≤ T) (t : ℝ≥0) {R : ℕ}
    (hR : (t : ℝ) * (2 * (20 * T * (1 + Real.log (T / δ)))) ≤ R) :
    dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X₁ ⊞₂ t • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X₂))
      (t • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X₁ ⊞₂ t • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X₂) ≤ 4 * t * δ + 1 := by
  have hle_101 : H X₁ ≤ T ^ 2 := by
    rw [← local_value_sq_eq (W := w.A.toNormalizedMeasureAction) h1]
    exact pow_le_pow_left₀ (matrix_norm_nonneg _) hn1 2
  have hle_122 : H X₂ ≤ T ^ 2 := by
    rw [← local_value_sq_eq (W := w.A.toNormalizedMeasureAction) h2]
    exact pow_le_pow_left₀ (matrix_norm_nonneg _) hn2 2
  obtain ⟨y₁, hy₁, hd₁, -⟩ := exists_rat_of_height_bound w.exists_bihomogeneous_coordinates h1 hT hδ hδ1 hle_101
  obtain ⟨y₂, hy₂, hd₂, -⟩ := exists_rat_of_height_bound w.exists_bihomogeneous_coordinates h2 hT hδ hδ1 hle_122
  set x := t • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X₁ ⊞₂ t • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X₂ with hx
  have exc_101 : (0 : ℝ) ≤ t := t.2
  have hu : filtration_level_condition (t • y₁ ⊞₂ t • y₂) ((R : ℕ) : ℝ) :=
    ((hy₁.range.smul t).box (hy₂.range.smul t)).mono (by linarith)
  have hd : dist x (t • y₁ ⊞₂ t • y₂) ≤ 2 * t * δ := by
    have e := MetricCone.dist_translate_scaled_sum (t • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X₁) (t • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X₂) (t • y₁) (t • y₂)
    rw [MetricCone.dist_smul_smul, MetricCone.dist_smul_smul, dist_comm (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X₁), dist_comm (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X₂)] at e
    have e1 := mul_le_mul_of_nonneg_left hd₁ exc_101
    have e2 := mul_le_mul_of_nonneg_left hd₂ exc_101
    linarith
  have h3 := IndependentSumNormalForm.dist_truncation_le_twice (x := x) hu
  have h4 := IndependentSumNormalForm.dist_rounding_le_truncation_add_one R x
  rw [dist_comm]
  linarith

theorem log_card_box_le_sq {σ : Type} [Fintype σ] [DecidableEq σ] {N : σ → ℕ} [∀ α, NeZero (N α)] {T : ℝ}
    (hT : 0 ≤ T) (hM : (Fintype.card σ : ℝ) ≤ T) (hN : ∀ α, Real.log (N α) ≤ T / 100) :
    Real.log (Fintype.card (Box N)) ≤ T ^ 2 := by
  have hcard : ((Fintype.card (Box N) : ℕ) : ℝ) = ∏ α, (N α : ℝ) := by
    simp only [ScaledFiltrationCompatibility.Box, Fintype.card_pi, ZMod.card]
    push_cast
    rfl
  rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
  have hsum : ∑ α, Real.log (N α) ≤ Fintype.card σ * (T / 100) := by
    have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hN α
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  nlinarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasure
