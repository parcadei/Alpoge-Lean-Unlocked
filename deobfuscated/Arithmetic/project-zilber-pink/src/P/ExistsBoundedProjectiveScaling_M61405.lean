module
public import P.RealWeightKernel_M71284
public import P.MulVolumeBallLeLintegralOfCircleAverag_M85265
public import P.SplittingIndexBounds_M15985
public import P.CubicSplittingHeightBounds_M52367
public import P.NumberFieldCoordinateConditions_M14197
public import P.TruncatedCoefficientLe_M21323
public import P.MeasurableIntegralLift_M56598

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeMeasureWeights
open analytic_differentiability_condition_24 com_125.FiniteCounting_4

def exists_bounded_projective_scaling (t μ : ℝ) : ℝ := real_weight_2 t μ

def normalized_coordinate_ratio (lam μ : ℝ) : ℝ := positive_part_div_scale lam μ

def exists_polynomial_testing_sequence (om : ℕ → ℝ → ℝ≥0) (μ : ℝ) : ℕ → ℝ := fun j => (om j μ : ℝ)

def optional_place_transition (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if 0 < μ then (f e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) i).toNNReal else 0

def pS (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  optional_place_transition (fun e al normalized_coordinate_ratio ω => analytic_differentiability_condition_24.p e al normalized_coordinate_ratio ω n) t lam e om

def rescaled_profile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  optional_place_transition (fun e al normalized_coordinate_ratio ω => analytic_differentiability_condition_24.q e al normalized_coordinate_ratio ω n) t lam e om

def rescaled_weights (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  optional_place_transition (fun e al normalized_coordinate_ratio ω => analytic_differentiability_condition_24.index_weight e al normalized_coordinate_ratio ω n) t lam e om

def transform_weight (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  optional_place_transition (fun e al normalized_coordinate_ratio ω => analytic_differentiability_condition_24.index_weight_2 e al normalized_coordinate_ratio ω n) t lam e om

def scaled_weight_family (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  optional_place_transition (fun e al normalized_coordinate_ratio ω i => if i < n then analytic_differentiability_condition_24.running_minimum e al normalized_coordinate_ratio ω n i - 1 / 2 else 0) t lam e om

def rescale_weight_family (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  optional_place_transition (fun e al normalized_coordinate_ratio ω i => if i < n then analytic_differentiability_condition_24.evaluate_siegel_family e al normalized_coordinate_ratio ω n i - 1 / 2 else 0) t lam e om

def subring_mem_of_generators (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  optional_place_transition (fun e al normalized_coordinate_ratio ω i => if i ≤ n then analytic_differentiability_condition_24.a' e al normalized_coordinate_ratio ω n i else 0) t lam e om

def coordinate_subspace (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  optional_place_transition (fun e al normalized_coordinate_ratio ω i => if i < n then analytic_differentiability_condition_24.c' e al normalized_coordinate_ratio ω n i else 0) t lam e om

structure PositiveScaleParameters (t lam e S : ℝ) (k i₀ n : ℕ) (om : ℕ → ℝ → ℝ≥0) : Prop where
  prime_measure_estimate_pos : 0 < t
  k_pos : 1 ≤ k
  log_node_product_eq_sum : lam = k * t
  ramification_index_pos : 0 < e
  linear_count_le_log_cube : e ≤ 1 / 4
  measure_eq_of_bound : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n
  concatenate_intervals : nonnegative_function_family_bound i₀ om
  valuation_bound_of_four_term_relation : ∀ i μ, (om i μ : ℝ) ≤ S
  exists_square_configuration : ∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (real_weight_kernel t lam μ) 0

variable {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

private lemma measurable_ratio_and_test_coordinates (h : PositiveScaleParameters t lam e S k i₀ n om) :
    (Measurable fun μ => exists_bounded_projective_scaling t μ) ∧ (Measurable fun μ => normalized_coordinate_ratio lam μ) ∧
      ∀ i, Measurable fun μ => exists_polynomial_testing_sequence om μ i :=
  ⟨measurable_const.min ((measurable_id'.max measurable_const).div_const t),
    (measurable_id'.max measurable_const).div_const lam, fun i => (h.concatenate_intervals.1 i).coe_nnreal_real⟩

private lemma measurable_rescaling_bound (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (N : ℕ)
    (B : ℝ) (hm : ∀ i, Measurable fun μ => f e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) i)
    (hB : ∀ i μ, 0 < μ → f e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) i ≤ B)
    (hmono : ∀ i μ, 0 < μ → f e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) (i + 1) ≤
      max (f e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) i) 0)
    (hz : ∀ i μ, 0 < μ → N ≤ i → f e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) i ≤ 0) :
    nonnegative_function_family_bound N (optional_place_transition f t lam e om) := by
  refine ⟨fun i => ?_, ⟨B.toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_const measurable_id) (hm i).real_toNNReal
      measurable_const
  · unfold optional_place_transition
    split_ifs with hμ
    · exact Real.toNNReal_le_toNNReal (hB i μ hμ)
    · exact bot_le
  · unfold optional_place_transition
    split_ifs with hμ
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal', Real.coe_toNNReal']
      exact max_le (hmono i μ hμ) (le_max_right _ _)
    · exact le_rfl
  · funext μ
    simp only [optional_place_transition, Pi.zero_apply]
    split_ifs with hμ
    · exact Real.toNNReal_of_nonpos (hz i μ hμ hi)
    · rfl

private lemma normalized_function_zero_bound (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) {μ : ℝ}
    (hμ : 0 < μ) : (optional_place_transition f t lam e om i μ : ℝ) = max (f e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) i) 0 := by
  simp only [optional_place_transition, if_pos hμ, Real.coe_toNNReal']

private lemma optional_place_transition_le (f : ℝ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) (μ B : ℝ)
    (hB0 : 0 ≤ B) (hB : 0 < μ → f e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) i ≤ B) :
    (optional_place_transition f t lam e om i μ : ℝ) ≤ B := by
  unfold optional_place_transition
  split_ifs with hμ
  · rw [Real.coe_toNNReal']
    exact max_le (hB hμ) hB0
  · simpa using hB0

private lemma eventually_lambda_pos (h : PositiveScaleParameters t lam e S k i₀ n om) : 0 < lam := by
  have ht := h.prime_measure_estimate_pos
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  rw [h.log_node_product_eq_sum]
  nlinarith

private lemma weight_kernel_le_one (h : PositiveScaleParameters t lam e S k i₀ n om) (μ : ℝ) : real_weight_kernel t lam μ ≤ 1 := by
  have h1 : real_weight_2 t μ ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ positive_part_div_scale lam μ := div_nonneg (le_max_right _ _) (eventually_lambda_pos h).le
  unfold real_weight_kernel
  linarith

theorem cubic_splitting_height_rescale (h : PositiveScaleParameters t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) :
    analytic_differentiability_condition_24.CubicSplittingHeightData e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n i₀ := by
  have ht := h.prime_measure_estimate_pos
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  have homogeneous_pred : 0 < lam := by rw [h.log_node_product_eq_sum]; nlinarith
  refine ⟨h.ramification_index_pos, h.linear_count_le_log_cube, ?_, min_le_left _ _, ?_, fun i => (om i μ).2, ?_, fun i hi => ?_,
    fun i => h.exists_square_configuration i μ, h.measure_eq_of_bound⟩
  · exact le_min zero_le_one (div_nonneg (le_max_right _ _) ht.le)
  · exact div_pos (lt_max_of_lt_left hμ) homogeneous_pred
  · exact antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.concatenate_intervals.2.2.1 i μ)
  · simp [exists_polynomial_testing_sequence, h.concatenate_intervals.2.2.2 i hi]

theorem scaled_coefficients_eq (h : PositiveScaleParameters t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) (i : ℕ) :
    (pS t lam e om n i μ : ℝ) = analytic_differentiability_condition_24.p e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n i ∧
    (rescaled_profile t lam e om n i μ : ℝ) = analytic_differentiability_condition_24.q e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n i ∧
    (i < n → (rescaled_weights t lam e om n i μ : ℝ) = analytic_differentiability_condition_24.index_weight e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n i ∧
      (transform_weight t lam e om n i μ : ℝ) = analytic_differentiability_condition_24.index_weight_2 e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n i ∧
      (scaled_weight_family t lam e om n i μ : ℝ) = analytic_differentiability_condition_24.running_minimum e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n i - 1 / 2 ∧
      (rescale_weight_family t lam e om n i μ : ℝ) = analytic_differentiability_condition_24.evaluate_siegel_family e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n i - 1 / 2 ∧
      (coordinate_subspace t lam e om n i μ : ℝ) = analytic_differentiability_condition_24.c' e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n i) ∧
    (i ≤ n → (subring_mem_of_generators t lam e om n i μ : ℝ) = analytic_differentiability_condition_24.a' e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n i) := by
  have H := cubic_splitting_height_rescale h hμ
  obtain ⟨tan_101, hqp, -, -⟩ := analytic_differentiability_condition_24.splitting_index_bounds H i
  have hw := H.weight_nonneg_4 i
  simp only [pS, rescaled_profile, rescaled_weights, transform_weight, scaled_weight_family, rescale_weight_family, coordinate_subspace, subring_mem_of_generators, normalized_function_zero_bound _ _ _ _ _ _ hμ]
  refine ⟨max_eq_left (by linarith), max_eq_left tan_101, fun hi => ?_, fun hi => ?_⟩
  · obtain ⟨hX, hY, -, -⟩ := analytic_differentiability_condition_24.cubic_splitting_height_bounds H i hi
    obtain ⟨h_loc_23044, h_loc_9271⟩ := analytic_differentiability_condition_24.initial_weight_eq H i hi
    simp only [if_pos hi]
    refine ⟨max_eq_left ?_, max_eq_left ?_, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left ?_⟩
    · rw [← h_loc_23044]
      exact le_max_right _ _
    · rw [← h_loc_9271]
      exact le_max_right _ _
    · unfold analytic_differentiability_condition_24.c'
      linarith
  · simp only [if_pos hi]
    refine max_eq_left ?_
    unfold analytic_differentiability_condition_24.a'
    linarith

theorem auxiliary_family_bounds (h : PositiveScaleParameters t lam e S k i₀ n om) :
    nonnegative_function_family_bound n (pS t lam e om n) ∧ nonnegative_function_family_bound n (rescaled_profile t lam e om n) ∧ nonnegative_function_family_bound n (rescaled_weights t lam e om n) ∧
      nonnegative_function_family_bound n (transform_weight t lam e om n) := by
  obtain ⟨hA, hP, hW⟩ := measurable_ratio_and_test_coordinates h
  have hS : ∀ μ i, exists_polynomial_testing_sequence om μ i ≤ S := fun μ i => h.valuation_bound_of_four_term_relation i μ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine measurable_rescaling_bound (fun e al normalized_coordinate_ratio ω => analytic_differentiability_condition_24.p e al normalized_coordinate_ratio ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_profile_sequence hA hP hW i) (fun i μ hμ => ?_)
      (fun i μ hμ => le_max_of_le_left (profile_succ_le (cubic_splitting_height_rescale h hμ) i))
      (fun i μ hμ hi => (profile_eq_zero_of_ge (cubic_splitting_height_rescale h hμ) hi).le)
    exact (analytic_differentiability_condition_24.splitting_index_bounds (cubic_splitting_height_rescale h hμ) i).2.2.1.trans (splitting_height_bound (cubic_splitting_height_rescale h hμ) (hS μ))
  · refine measurable_rescaling_bound (fun e al normalized_coordinate_ratio ω => analytic_differentiability_condition_24.q e al normalized_coordinate_ratio ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_quotient_profile hA hP hW i) (fun i μ hμ => ?_)
      (fun i μ hμ => le_max_of_le_left (cubic_height_recurrence (cubic_splitting_height_rescale h hμ) i))
      (fun i μ hμ hi => (scalar_eq_zero_of_zero_map (cubic_splitting_height_rescale h hμ) hi).le)
    exact ((analytic_differentiability_condition_24.splitting_index_bounds (cubic_splitting_height_rescale h hμ) i).2.1.trans (analytic_differentiability_condition_24.splitting_index_bounds (cubic_splitting_height_rescale h hμ) i).2.2.1).trans
      (splitting_height_bound (cubic_splitting_height_rescale h hμ) (hS μ))
  · exact measurable_rescaling_bound (fun e al normalized_coordinate_ratio ω => analytic_differentiability_condition_24.index_weight e al normalized_coordinate_ratio ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_index_weight hA hP hW i) (fun i μ hμ => index_weight_le (cubic_splitting_height_rescale h hμ) (hS μ) i)
      (fun i μ hμ => index_weight_succ_le (cubic_splitting_height_rescale h hμ) i) (fun i μ hμ hi => (index_weight_eq_zero_of_le (cubic_splitting_height_rescale h hμ) hi).le)
  · exact measurable_rescaling_bound (fun e al normalized_coordinate_ratio ω => analytic_differentiability_condition_24.index_weight_2 e al normalized_coordinate_ratio ω n) t lam e om n (S + 1 + n)
      (fun i => measurable_secondary_index_weight hA hP hW i) (fun i μ hμ => secondary_index_weight_le (cubic_splitting_height_rescale h hμ) (hS μ) i)
      (fun i μ hμ => index_weight_succ_le_max (cubic_splitting_height_rescale h hμ) i) (fun i μ hμ hi => (second_index_weight_eq_zero_of_le (cubic_splitting_height_rescale h hμ) hi).le)

theorem coordinate_family_bounds (h : PositiveScaleParameters t lam e S k i₀ n om) :
    nonnegative_function_family_bound n (scaled_weight_family t lam e om n) ∧ nonnegative_function_family_bound n (rescale_weight_family t lam e om n) ∧ nonnegative_function_family_bound n (coordinate_subspace t lam e om n) ∧
      nonnegative_function_family_bound (n + 1) (subring_mem_of_generators t lam e om n) := by
  obtain ⟨hA, hP, hW⟩ := measurable_ratio_and_test_coordinates h
  have hS : ∀ μ i, exists_polynomial_testing_sequence om μ i ≤ S := fun μ i => h.valuation_bound_of_four_term_relation i μ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine measurable_rescaling_bound (fun e al normalized_coordinate_ratio ω i => if i < n then analytic_differentiability_condition_24.running_minimum e al normalized_coordinate_ratio ω n i - 1 / 2 else 0) t lam e om n
      (S + 1 + n)
      (fun i => Measurable.ite (MeasurableSet.const _) ((measurable_running_minimum hA hP hW i).sub_const _) measurable_const)
      (fun i μ hμ => shifted_running_min_le (cubic_splitting_height_rescale h hμ) (hS μ) i) (fun i μ hμ => truncated_running_minimum_succ (cubic_splitting_height_rescale h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine measurable_rescaling_bound (fun e al normalized_coordinate_ratio ω i => if i < n then analytic_differentiability_condition_24.evaluate_siegel_family e al normalized_coordinate_ratio ω n i - 1 / 2 else 0) t lam e om n
      (S + 1 + n)
      (fun i => Measurable.ite (MeasurableSet.const _) ((measurable_siegel_family hA hP hW i).sub_const _) measurable_const)
      (fun i μ hμ => shifted_siegel_value_le (cubic_splitting_height_rescale h hμ) (hS μ) i) (fun i μ hμ => truncated_siegel_family_succ (cubic_splitting_height_rescale h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine measurable_rescaling_bound (fun e al normalized_coordinate_ratio ω i => if i < n then analytic_differentiability_condition_24.c' e al normalized_coordinate_ratio ω n i else 0) t lam e om n
      (S + 1 + n) (fun i => Measurable.ite (MeasurableSet.const _) (measurable_coefficient_profile hA hP hW i) measurable_const)
      (fun i μ hμ => truncated_cubic_coefficient_le (cubic_splitting_height_rescale h hμ) (hS μ) i) (fun i μ hμ => exists_supported_derivation_remainder (cubic_splitting_height_rescale h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i < n by omega), le_refl]
  · refine measurable_rescaling_bound (fun e al normalized_coordinate_ratio ω i => if i ≤ n then analytic_differentiability_condition_24.a' e al normalized_coordinate_ratio ω n i else 0) t lam e om (n + 1)
      (S + 1 + n) (fun i => Measurable.ite (MeasurableSet.const _) (measurable_auxiliary_coefficient hA hP hW i) measurable_const)
      (fun i μ hμ => truncated_coefficient_le (cubic_splitting_height_rescale h hμ) (hS μ) i) (fun i μ hμ => truncated_coefficient_succ (cubic_splitting_height_rescale h hμ) i)
      (fun i μ hμ hi => ?_)
    simp only [if_neg (show ¬ i ≤ n by omega), le_refl]

theorem induction_family_bounds (h : PositiveScaleParameters t lam e S k i₀ n om) :
    nonnegative_function_family_bound n (com_125.function_adjusted_bound (real_weight_kernel t lam) e om) ∧ nonnegative_function_family_bound n (com_125.adjusted_scale_bound e om) := by
  obtain ⟨hA, hP, hW⟩ := measurable_ratio_and_test_coordinates h
  have he := h.ramification_index_pos
  have hn : i₀ + 3 ≤ n := cubic_index_add_three_le (cubic_splitting_height_rescale h one_pos)
  have hanti : ∀ μ, Antitone (exists_polynomial_testing_sequence om μ) := fun μ =>
    antitone_nat_of_succ_le fun i => NNReal.coe_le_coe.2 (h.concatenate_intervals.2.2.1 i μ)
  have hz : ∀ μ i, i₀ ≤ i → exists_polynomial_testing_sequence om μ i = 0 := fun μ i hi => by simp [exists_polynomial_testing_sequence, h.concatenate_intervals.2.2.2 i hi]
  have hS : ∀ μ i, exists_polynomial_testing_sequence om μ i ≤ S := fun μ i => h.valuation_bound_of_four_term_relation i μ
  refine ⟨⟨fun i => (pointwise_polynomial_bound hA hP hW i).real_toNNReal, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_,
    fun i hi => ?_⟩, ⟨fun i => ?_, ⟨(S + 1).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩⟩
  · exact Real.toNNReal_le_toNNReal (adjusted_bound_le _ (weight_kernel_le_one h μ) he (hS μ) (om 0 μ).2 i)
  · exact Real.toNNReal_le_toNNReal (adjusted_function_succ_le _ (hanti μ) i)
  · funext μ
    simp only [com_125.function_adjusted_bound, Pi.zero_apply]
    rw [adjusted_function_eq_zero (w := fun j => (om j μ : ℝ)) _ he (hz μ) hn hi, Real.toNNReal_zero]
  · unfold com_125.adjusted_scale_bound RealMeasure_1.adjusted_scale_bound
    exact ((((hW i).add (hW (i + 1))).div_const 2).sub_const e).max measurable_const |>.real_toNNReal
  · exact Real.toNNReal_le_toNNReal (adjusted_scale_bound_le he (hS μ) (om 0 μ).2 i)
  · exact Real.toNNReal_le_toNNReal (adjusted_scale_succ_le (hanti μ) i)
  · funext μ
    simp only [com_125.adjusted_scale_bound, Pi.zero_apply]
    rw [adjusted_scale_eq_zero (w := fun j => (om j μ : ℝ)) he (hz μ) hn hi, Real.toNNReal_zero]

theorem coe_scale_bound_eq (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (i : ℕ) (μ : ℝ) :
    (com_125.function_adjusted_bound (real_weight_kernel t lam) e om i μ : ℝ) = analytic_differentiability_condition_24.variable_degree_and_coeff_sum_le e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) i ∧
      (com_125.adjusted_scale_bound e om i μ : ℝ) = analytic_differentiability_condition_24.index_scale e (exists_polynomial_testing_sequence om μ) i := by
  exact ⟨Real.coe_toNNReal _ (le_max_right _ _), Real.coe_toNNReal _ (le_max_right _ _)⟩

theorem scale_parameters_le (h : PositiveScaleParameters t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    (pS t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (rescaled_profile t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (rescaled_weights t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (transform_weight t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (scaled_weight_family t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (rescale_weight_family t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (subring_mem_of_generators t lam e om n i μ : ℝ) ≤ S + n + 2 ∧ (coordinate_subspace t lam e om n i μ : ℝ) ≤ S + n + 2 ∧
      (com_125.function_adjusted_bound (real_weight_kernel t lam) e om i μ : ℝ) ≤ S + n + 2 ∧ (com_125.adjusted_scale_bound e om i μ : ℝ) ≤ S + n + 2 := by
  have hS : ∀ i, exists_polynomial_testing_sequence om μ i ≤ S := fun i => h.valuation_bound_of_four_term_relation i μ
  have hw0 : 0 ≤ exists_polynomial_testing_sequence om μ 0 := (om 0 μ).2
  have hS0 : 0 ≤ S := hw0.trans (hS 0)
  have hB0 : (0 : ℝ) ≤ S + n + 2 := by positivity
  have h_loc_20404 : ∀ x : ℝ, x ≤ S + 1 + n → x ≤ S + n + 2 := fun x hx => by linarith
  refine ⟨optional_place_transition_le (fun e al normalized_coordinate_ratio ω => analytic_differentiability_condition_24.p e al normalized_coordinate_ratio ω n) t lam e om i μ _ hB0 fun hμ => h_loc_20404 _
      ((analytic_differentiability_condition_24.splitting_index_bounds (cubic_splitting_height_rescale h hμ) i).2.2.1.trans (splitting_height_bound (cubic_splitting_height_rescale h hμ) hS)),
    optional_place_transition_le (fun e al normalized_coordinate_ratio ω => analytic_differentiability_condition_24.q e al normalized_coordinate_ratio ω n) t lam e om i μ _ hB0 fun hμ => h_loc_20404 _
      (((analytic_differentiability_condition_24.splitting_index_bounds (cubic_splitting_height_rescale h hμ) i).2.1.trans (analytic_differentiability_condition_24.splitting_index_bounds (cubic_splitting_height_rescale h hμ) i).2.2.1).trans
        (splitting_height_bound (cubic_splitting_height_rescale h hμ) hS)),
    optional_place_transition_le (fun e al normalized_coordinate_ratio ω => analytic_differentiability_condition_24.index_weight e al normalized_coordinate_ratio ω n) t lam e om i μ _ hB0 fun hμ => h_loc_20404 _
      (index_weight_le (cubic_splitting_height_rescale h hμ) hS i),
    optional_place_transition_le (fun e al normalized_coordinate_ratio ω => analytic_differentiability_condition_24.index_weight_2 e al normalized_coordinate_ratio ω n) t lam e om i μ _ hB0 fun hμ => h_loc_20404 _
      (secondary_index_weight_le (cubic_splitting_height_rescale h hμ) hS i),
    optional_place_transition_le (fun e al normalized_coordinate_ratio ω i => if i < n then analytic_differentiability_condition_24.running_minimum e al normalized_coordinate_ratio ω n i - 1 / 2 else 0) t lam e om i μ _ hB0
      fun hμ => h_loc_20404 _ (shifted_running_min_le (cubic_splitting_height_rescale h hμ) hS i),
    optional_place_transition_le (fun e al normalized_coordinate_ratio ω i => if i < n then analytic_differentiability_condition_24.evaluate_siegel_family e al normalized_coordinate_ratio ω n i - 1 / 2 else 0) t lam e om i μ _ hB0
      fun hμ => h_loc_20404 _ (shifted_siegel_value_le (cubic_splitting_height_rescale h hμ) hS i),
    optional_place_transition_le (fun e al normalized_coordinate_ratio ω i => if i ≤ n then analytic_differentiability_condition_24.a' e al normalized_coordinate_ratio ω n i else 0) t lam e om i μ _ hB0
      fun hμ => h_loc_20404 _ (truncated_coefficient_le (cubic_splitting_height_rescale h hμ) hS i),
    optional_place_transition_le (fun e al normalized_coordinate_ratio ω i => if i < n then analytic_differentiability_condition_24.c' e al normalized_coordinate_ratio ω n i else 0) t lam e om i μ _ hB0
      fun hμ => h_loc_20404 _ (truncated_cubic_coefficient_le (cubic_splitting_height_rescale h hμ) hS i), ?_, ?_⟩
  · rw [(coe_scale_bound_eq t lam e om i μ).1]
    have h1 : analytic_differentiability_condition_24.variable_degree_and_coeff_sum_le e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) i ≤ S + 1 :=
      adjusted_bound_le _ (weight_kernel_le_one h μ) h.ramification_index_pos hS hw0 i
    linarith
  · rw [(coe_scale_bound_eq t lam e om i μ).2]
    have h1 : analytic_differentiability_condition_24.index_scale e (exists_polynomial_testing_sequence om μ) i ≤ S + 1 := adjusted_scale_bound_le h.ramification_index_pos hS hw0 i
    linarith

end com_125.PrimeMeasureWeights
