module
public import P.ExistsBoundedProjectiveScaling_M61405
public import P.ExistsCommonNumberField_M45846
public import P.ProjectiveScalarExtension_M37276
public import P.LieRepresentationOfAdjointGeneration_M49111

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeMeasureWeights
open Cone

variable {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

private theorem splitting_index_add_three_le (h : PositiveScaleParameters t lam e S k i₀ n om) : i₀ + 3 ≤ n := by
  have h1 := h.measure_eq_of_bound
  have h2 : 0 < 1 / (2 * e) := by have := h.ramification_index_pos; positivity
  have h3 : (i₀ : ℝ) + 3 ≤ n := by linarith
  exact_mod_cast h3

private theorem adjusted_weight_nonneg {e al normalized_coordinate_ratio : ℝ} {ω : ℕ → ℝ} {n i₀ : ℕ} (H : analytic_differentiability_condition_24.CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (j : ℕ) :
    0 ≤ analytic_differentiability_condition_24.a' e al normalized_coordinate_ratio ω n j := by
  unfold analytic_differentiability_condition_24.a'
  have h1 := H.weight_nonneg_4 j
  have h2 := (analytic_differentiability_condition_24.splitting_index_bounds H j).1
  linarith

private theorem adjusted_companion_nonneg {e al normalized_coordinate_ratio : ℝ} {ω : ℕ → ℝ} {n i₀ : ℕ} (H : analytic_differentiability_condition_24.CubicSplittingHeightData e al normalized_coordinate_ratio ω n i₀) (j : ℕ) :
    0 ≤ analytic_differentiability_condition_24.c' e al normalized_coordinate_ratio ω n j := by
  unfold analytic_differentiability_condition_24.c'
  have h1 := H.weight_nonneg_4 j
  have h2 := (analytic_differentiability_condition_24.splitting_index_bounds H j).1
  have h3 := (analytic_differentiability_condition_24.splitting_index_bounds H j).2.1
  linarith

private theorem to_nnreal_sub_half_add_half {x : ℝ} (hx : 1 / 2 ≤ x) : x.toNNReal = (x - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ x - 1 / 2 := by linarith
  simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Real.coe_toNNReal _ h0,
    Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ x)]
  ring

private theorem to_nnreal_min_average_shift {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hx : 1 / 2 ≤ min A ((A + C) / 2)) :
    min A.toNNReal ((A.toNNReal + C.toNNReal) / 2) = (min A ((A + C) / 2) - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ min A ((A + C) / 2) - 1 / 2 := by linarith
  simp only [NNReal.coe_min, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Real.coe_toNNReal _ hA, Real.coe_toNNReal _ hC, Real.coe_toNNReal _ h0]
  ring

private theorem max_average_eq_shifted_max {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hx : 1 / 2 ≤ max C ((A + C) / 2)) :
    max C.toNNReal ((A.toNNReal + C.toNNReal) / 2) = (max C ((A + C) / 2) - 1 / 2).toNNReal + 1 / 2 := by
  apply NNReal.eq
  have h0 : 0 ≤ max C ((A + C) / 2) - 1 / 2 := by linarith
  simp only [NNReal.coe_max, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Real.coe_toNNReal _ hA, Real.coe_toNNReal _ hC, Real.coe_toNNReal _ h0]
  ring

private theorem positive_part_eq_scaled_min {k t lam μ a b : ℝ} (ht : 0 < t) (homogeneous_pred : lam = k * t) (h_le_6593 : 0 < lam) :
    max (k * (2 * min (t * a - t * b) μ - (t * a - t * b)) - 2 * μ) 0 =
      lam * max (2 * min (a - b) (μ / t) - (a - b) - 2 * (μ / lam)) 0 := by
  have h1 : min (t * a - t * b) μ = t * min (a - b) (μ / t) := by
    rw [mul_min_of_nonneg _ _ ht.le]
    congr 1
    · ring
    · field_simp
  have prime_condition_of_integral_matrix : k * t ≠ 0 := by rw [← homogeneous_pred]; exact h_le_6593.ne'
  rw [h1, mul_max_of_nonneg _ _ h_le_6593.le, mul_zero]
  congr 1
  have matrix_comparison_of_local_data : k ≠ 0 := left_ne_zero_of_mul prime_condition_of_integral_matrix
  have exc_101 : t ≠ 0 := ht.ne'
  rw [homogeneous_pred]
  field_simp

theorem prime_weight_subring_coordinate_bound (h : PositiveScaleParameters t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    min_average_profile (subring_mem_of_generators t lam e om n) (coordinate_subspace t lam e om n) i μ = scaled_weight_family t lam e om n i μ + bal_100 (n + 1) Set.univ i μ / 2 := by
  have H := cubic_splitting_height_rescale h hμ
  have hn := splitting_index_add_three_le h
  cases i with
  | zero =>
    have h1 := (analytic_differentiability_condition_24.cubic_splitting_height_bounds H 0 (by omega)).1
    simp only [min_average_profile, subring_mem_of_generators, scaled_weight_family, optional_place_transition, ite_eq_left hμ, ite_eq_left (Nat.zero_le n), ite_eq_left (show 0 < n by omega), bal_100,
      ite_eq_left (show 0 < n + 1 by omega), Set.indicator_univ, Pi.one_apply]
    have e0 : analytic_differentiability_condition_24.running_minimum e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n 0 = analytic_differentiability_condition_24.a' e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n 0 := rfl
    rw [e0] at h1 ⊢
    exact to_nnreal_sub_half_add_half h1
  | succ m =>
    have e1 : analytic_differentiability_condition_24.running_minimum e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n (m + 1) =
        min (analytic_differentiability_condition_24.a' e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n (m + 1))
          ((analytic_differentiability_condition_24.a' e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n (m + 1) + analytic_differentiability_condition_24.c' e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n m) / 2) :=
      rfl
    rcases lt_trichotomy (m + 1) n with hm | hm | hm
    · have h1 := (analytic_differentiability_condition_24.cubic_splitting_height_bounds H (m + 1) hm).1
      simp only [min_average_profile, subring_mem_of_generators, scaled_weight_family, coordinate_subspace, optional_place_transition, ite_eq_left hμ, ite_eq_left hm.le, ite_eq_left hm, ite_eq_left (show m < n by omega), bal_100,
        ite_eq_left (show m + 1 < n + 1 by omega), Set.indicator_univ, Pi.one_apply]
      rw [e1] at h1 ⊢
      exact to_nnreal_min_average_shift (adjusted_weight_nonneg H _) (adjusted_companion_nonneg H _) h1
    · have h1 : analytic_differentiability_condition_24.running_minimum e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n (m + 1) = 1 / 2 := by
        rw [hm]; exact analytic_differentiability_condition_24.running_minimum_self H
      rw [e1] at h1
      simp only [min_average_profile, subring_mem_of_generators, scaled_weight_family, coordinate_subspace, optional_place_transition, ite_eq_left hμ, ite_eq_left hm.le, ite_eq_right (show ¬ m + 1 < n by omega),
        ite_eq_left (show m < n by omega), bal_100, ite_eq_left (show m + 1 < n + 1 by omega), Set.indicator_univ,
        Pi.one_apply, Real.toNNReal_zero, zero_add]
      rw [to_nnreal_min_average_shift (adjusted_weight_nonneg H _) (adjusted_companion_nonneg H _) h1.ge, h1]
      simp
    · simp only [min_average_profile, subring_mem_of_generators, scaled_weight_family, optional_place_transition, ite_eq_left hμ, ite_eq_right (show ¬ m + 1 ≤ n by omega),
        ite_eq_right (show ¬ m + 1 < n by omega), bal_100, ite_eq_right (show ¬ m + 1 < n + 1 by omega), Real.toNNReal_zero,
        Pi.zero_apply]
      simp

theorem prime_weight_coordinate_subspace_comparison (h : PositiveScaleParameters t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    combine_profiles_1 (subring_mem_of_generators t lam e om n) (coordinate_subspace t lam e om n) i μ = rescale_weight_family t lam e om n i μ + bal_100 n Set.univ i μ / 2 := by
  have H := cubic_splitting_height_rescale h hμ
  by_cases hi : i < n
  · have h1 := (analytic_differentiability_condition_24.cubic_splitting_height_bounds H i hi).2.1
    simp only [combine_profiles_1, subring_mem_of_generators, coordinate_subspace, rescale_weight_family, optional_place_transition, ite_eq_left hμ, ite_eq_left hi, ite_eq_left (show i + 1 ≤ n by omega), bal_100,
      Set.indicator_univ, Pi.one_apply]
    have e1 : analytic_differentiability_condition_24.evaluate_siegel_family e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n i =
        max (analytic_differentiability_condition_24.c' e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n i)
          ((analytic_differentiability_condition_24.a' e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n (i + 1) + analytic_differentiability_condition_24.c' e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n i) / 2) :=
      rfl
    rw [e1] at h1 ⊢
    exact max_average_eq_shifted_max (adjusted_weight_nonneg H _) (adjusted_companion_nonneg H _) h1
  · simp only [combine_profiles_1, subring_mem_of_generators, coordinate_subspace, rescale_weight_family, optional_place_transition, ite_eq_left hμ, ite_eq_right hi, ite_eq_right (show ¬ i + 1 ≤ n by omega), bal_100,
      Real.toNNReal_zero, Pi.zero_apply]
    simp

private theorem to_nnreal_sub_half_sub {x e y : ℝ} (he : 0 ≤ e) (hx : 1 / 2 ≤ x) (hy : max (x - analytic_differentiability_condition_24.exists_rational_intertwiner_of_weight_vanishing e) 0 = y) :
    (x - 1 / 2).toNNReal - e.toNNReal = y.toNNReal := by
  apply NNReal.eq
  rw [NNReal.coe_sub_def, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ he, ← hy,
    Real.coe_toNNReal _ (le_max_right _ _)]
  unfold analytic_differentiability_condition_24.exists_rational_intertwiner_of_weight_vanishing
  congr 1
  ring

theorem rescaled_weight_sub_error (h : PositiveScaleParameters t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    scaled_weight_family t lam e om n i μ - e.toNNReal = rescaled_weights t lam e om n i μ ∧
      rescale_weight_family t lam e om n i μ - e.toNNReal = transform_weight t lam e om n i μ := by
  by_cases hμ : 0 < μ
  · have H := cubic_splitting_height_rescale h hμ
    by_cases hi : i < n
    · have hp := analytic_differentiability_condition_24.initial_weight_eq H i hi
      have h1 := analytic_differentiability_condition_24.cubic_splitting_height_bounds H i hi
      simp only [scaled_weight_family, rescale_weight_family, rescaled_weights, transform_weight, optional_place_transition, ite_eq_left hμ, ite_eq_left hi]
      exact ⟨to_nnreal_sub_half_sub h.ramification_index_pos.le h1.1 hp.1, to_nnreal_sub_half_sub h.ramification_index_pos.le h1.2.1 hp.2⟩
    · have hs := auxiliary_family_bounds h
      rw [congrFun (hs.2.2.1.2.2.2 i (not_lt.1 hi)) μ, congrFun (hs.2.2.2.2.2.2 i (not_lt.1 hi)) μ]
      simp [scaled_weight_family, rescale_weight_family, optional_place_transition, hμ, hi]
  · simp [scaled_weight_family, rescale_weight_family, rescaled_weights, transform_weight, optional_place_transition, hμ]

theorem successive_measure_bounds (h : PositiveScaleParameters t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (rescaled_profile t lam e om n i μ ≤ pS t lam e om n i μ ∧ pS t lam e om n (i + 1) μ ≤ rescaled_profile t lam e om n i μ) ∧
    (transform_weight t lam e om n i μ ≤ rescaled_weights t lam e om n i μ ∧ rescaled_weights t lam e om n (i + 1) μ ≤ transform_weight t lam e om n i μ) ∧
    (rescale_weight_family t lam e om n i μ ≤ scaled_weight_family t lam e om n i μ ∧ scaled_weight_family t lam e om n (i + 1) μ ≤ rescale_weight_family t lam e om n i μ) ∧
    (com_125.adjusted_scale_bound e om i μ ≤ com_125.function_adjusted_bound (real_weight_kernel t lam) e om i μ ∧
      com_125.function_adjusted_bound (real_weight_kernel t lam) e om (i + 1) μ ≤ com_125.adjusted_scale_bound e om i μ) := by
  have H := cubic_splitting_height_rescale h hμ
  have hu : rescale_weight_family t lam e om n i μ ≤ scaled_weight_family t lam e om n i μ ∧
      scaled_weight_family t lam e om n (i + 1) μ ≤ rescale_weight_family t lam e om n i μ := by
    have hs := coordinate_family_bounds h
    by_cases hi : i < n
    · have h1 := analytic_differentiability_condition_24.cubic_splitting_height_bounds H i hi
      have c0 := (scaled_coefficients_eq h hμ i).2.2.1 hi
      refine ⟨?_, ?_⟩
      · rw [← NNReal.coe_le_coe, c0.2.2.1, c0.2.2.2.1]
        linarith [h1.2.2.1]
      · by_cases hi1 : i + 1 < n
        · have c1 := (scaled_coefficients_eq h hμ (i + 1)).2.2.1 hi1
          rw [← NNReal.coe_le_coe, c1.2.2.1, c0.2.2.2.1]
          linarith [h1.2.2.2]
        · rw [congrFun (hs.1.2.2.2 (i + 1) (not_lt.1 hi1)) μ]
          exact zero_le
    · rw [congrFun (hs.1.2.2.2 i (not_lt.1 hi)) μ, congrFun (hs.2.1.2.2.2 i (not_lt.1 hi)) μ,
        congrFun (hs.1.2.2.2 (i + 1) (by omega)) μ]
      exact ⟨le_rfl, le_rfl⟩
  have hx := rescaled_weight_sub_error h i μ
  have hx1 := rescaled_weight_sub_error h (i + 1) μ
  refine ⟨?_, ?_, hu, ?_⟩
  · have c0 := scaled_coefficients_eq h hμ i
    have c1 := scaled_coefficients_eq h hμ (i + 1)
    have hq := analytic_differentiability_condition_24.splitting_index_bounds H i
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, c0.1, c0.2.1]
      exact hq.2.1
    · rw [← NNReal.coe_le_coe, c1.1, c0.2.1]
      exact hq.2.2.2
  · rw [← hx.1, ← hx.2, ← hx1.1]
    exact ⟨tsub_le_tsub_right hu.1 _, tsub_le_tsub_right hu.2 _⟩
  · have hb := analytic_differentiability_condition_24.succ_coordinate_bound_le_index_scale H i
    have c0 := coe_scale_bound_eq t lam e om i μ
    have c1 := coe_scale_bound_eq t lam e om (i + 1) μ
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, c0.1, c0.2]
      exact hb.1
    · rw [← NNReal.coe_le_coe, c1.1, c0.2]
      exact hb.2

theorem projective_family_const_weight {p : ℕ} [Fact p.Prime] (hw : pri_102) (h : PositiveScaleParameters t lam e S k i₀ n om)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = k) (m : ℕ) (hm : m < n) {μ : ℝ} (hμ : μ ∈ Ari_102.Pri_101.ima_100 p) :
    projective_family_weight N (fun _ i μ => t.toNNReal * rescaled_weights t lam e om n i μ - t.toNNReal * transform_weight t lam e om n i μ) m μ =
      PrimeIntegrals_1.rescaled_weight_family t lam e om n m μ := by
  have hμ0 : 0 < μ := by
    rw [hw.1 p] at hμ
    exact lt_trans one_pos hμ.1
  have H := cubic_splitting_height_rescale h hμ0
  have hc := scaled_coefficients_eq h hμ0 m
  have hx := (hc.2.2.1 hm).1
  have hy := (hc.2.2.1 hm).2.1
  have hb := coe_scale_bound_eq t lam e om m μ
  have hI := successive_measure_bounds h m hμ0
  have ht := h.prime_measure_estimate_pos
  have homogeneous_pred : 0 < lam := by
    rw [h.log_node_product_eq_sum]
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
    positivity
  have dependent_of_height_axioms : exists_bounded_projective_scaling t μ = min 1 (μ / t) := by simp [exists_bounded_projective_scaling, real_weight_2, max_eq_left hμ0.le]
  have hph : normalized_coordinate_ratio lam μ = μ / lam := by simp [normalized_coordinate_ratio, positive_part_div_scale, max_eq_left hμ0.le]
  have weight_difference_bound := analytic_differentiability_condition_24.local_component_at_zero_1 H m hm (div_nonneg hμ0.le ht.le) dependent_of_height_axioms.symm
  unfold analytic_differentiability_condition_24.d at weight_difference_bound
  have hD : ((t.toNNReal * rescaled_weights t lam e om n m μ - t.toNNReal * transform_weight t lam e om n m μ : ℝ≥0) : ℝ) =
      t * analytic_differentiability_condition_24.index_weight e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n m - t * analytic_differentiability_condition_24.index_weight_2 e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) n m := by
    rw [NNReal.coe_sub (by gcongr; exact hI.2.1.1), NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ ht.le,
      hx, hy]
  have hR : ((pS t lam e om n m μ - rescaled_profile t lam e om n m μ + com_125.function_adjusted_bound (real_weight_kernel t lam) e om m μ -
      com_125.adjusted_scale_bound e om m μ : ℝ≥0) : ℝ) = analytic_differentiability_condition_24.local_component_lifting e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) m +
        analytic_differentiability_condition_24.variable_degree_and_coeff_sum_le e (exists_bounded_projective_scaling t μ) (normalized_coordinate_ratio lam μ) (exists_polynomial_testing_sequence om μ) m - analytic_differentiability_condition_24.index_scale e (exists_polynomial_testing_sequence om μ) m := by
    rw [NNReal.coe_sub (le_trans hI.2.2.2.1 le_add_self), NNReal.coe_add, NNReal.coe_sub hI.1.1, hc.1, hc.2.1,
      hb.1, hb.2]
    unfold analytic_differentiability_condition_24.p
    ring
  apply NNReal.eq
  simp only [projective_family_weight, PrimeIntegrals_1.rescaled_weight_family, PrimeIntegrals_1.rescaled_error_profile, PrimeIntegrals_1.rescaled_error_bound, PrimeIntegrals_1.perturbed_bound]
  rw [Finset.sum_const, hN, nsmul_eq_mul, Real.coe_toNNReal', NNReal.coe_mul, Real.coe_toNNReal _ homogeneous_pred.le, hR, hD,
    positive_part_eq_scaled_min ht h.log_node_product_eq_sum homogeneous_pred, ← hph, weight_difference_bound]

end com_125.PrimeMeasureWeights
