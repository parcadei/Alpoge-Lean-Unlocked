module

public import P.DiscretizedProfile_M23841
public import P.TendstoCenteredValueLog_M78726
public import P.BoundOfDisjointPrimeSupports_M24894
public import P.MeasureComplFundamentalInterval_M70446

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section FiniteIndexData_1

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem measurable_concatenate_intervals_1 (P : RootEnumerationCertificate) (h η : ℝ) (j : ℕ) : Measurable (RootEnumerationCertificate.concatenate_intervals P h η j) := by
  unfold RootEnumerationCertificate.concatenate_intervals
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have hg : Measurable fun μ : ℝ => Real.log (μ / h) / η :=
    (Real.measurable_log.comp (measurable_id.div_const h)).div_const η
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp (Int.measurable_ceil.comp hg)

theorem measurable_sign_order_slice {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (Θ : ℝ) (α j : ℕ) :
    Measurable (slice D Θ (indexed_sign_order (n := k) f h η r h β i) α j) := by
  have hc : Measurable (local_weight_1 (n := k) f h η β.1 j) := by
    have : local_weight_1 (n := k) f h η β.1 j = fun μ => ∑ k' : Fin k, RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation fun k'' => f β.1 k'' - k') h η j μ := by
      funext μ
      simp [local_weight_1, Finset.sum_apply]
    rw [this]
    exact Finset.measurable_sum _ fun k' _ => measurable_concatenate_intervals_1 _ _ _ _
  have hb : Measurable (coordinate_weight_family f h η β j) := measurable_concatenate_intervals_1 _ _ _ _
  have h_loc_16179 : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i).toNNReal := by
    fun_prop
  have height_bihomogeneous_le : Measurable (indexed_sign_order (n := k) f h η r h β i j) := by
    show Measurable fun μ => local_weight_1 (n := k) f h η β.1 j μ +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i).toNNReal * coordinate_weight_family f h η β j μ
    exact hc.add (h_loc_16179.mul hb)
  unfold slice
  exact measurable_const.min (measurable_real_toNNReal.comp
    (((measurable_const.mul (measurable_coe_nnreal_real.comp height_bihomogeneous_le)).div_const Θ).sub_const _))

theorem slice_le_one (D : ℕ) (Θ : ℝ) (a : ℕ → ℝ → ℝ≥0) (α j : ℕ) (μ : ℝ) : (slice D Θ a α j μ : ℝ) ≤ 1 := by
  unfold slice
  exact_mod_cast min_le_left _ _

theorem refined_interval_weight_le_one (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation g) h η j μ : ℝ) ≤ 1 := by
  unfold RootEnumerationCertificate.concatenate_intervals RootEnumerationCertificate.exists_refined_invariant_approximation
  split_ifs <;> simp

theorem measure_exp_interval_le (p : ℕ) [Fact p.Prime] (hh : 0 < h) (hβ : 0 ≤ β₀) :
    (rea_101 p).real (Set.Ioc h (h * Real.exp β₀)) ≤ β₀ := by
  have hsub : Set.Ioc h (h * Real.exp β₀) ⊆ Real.log ⁻¹' Set.Ioc (Real.log h) (Real.log h + β₀) := by
    intro μ hμ
    have hμ0 : 0 < μ := hh.trans hμ.1
    refine ⟨Real.log_lt_log hh hμ.1, ?_⟩
    calc Real.log μ ≤ Real.log (h * Real.exp β₀) := Real.log_le_log hμ0 hμ.2
      _ = Real.log h + β₀ := by rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp]
  have is_unit_of_matrix_base_change : rea_101 p (Real.log ⁻¹' Set.Ioc (Real.log h) (Real.log h + β₀)) ≤ ENNReal.ofReal β₀ := by
    rw [← Measure.map_apply Real.measurable_log measurableSet_Ioc, Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6.map_log_real_line_measure (p := p)]
    calc (volume.restrict (Set.Ico 0 (0 + Real.log p))) (Set.Ioc (Real.log h) (Real.log h + β₀))
        ≤ volume (Set.Ioc (Real.log h) (Real.log h + β₀)) := Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal β₀ := by rw [Real.volume_Ioc]; ring_nf
  have h1 : rea_101 p (Set.Ioc h (h * Real.exp β₀)) ≤ ENNReal.ofReal β₀ := (measure_mono hsub).trans is_unit_of_matrix_base_change
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal hβ h1

theorem measure_exp_interval_le_one_hundredth (p : ℕ) [Fact p.Prime] (hh : 0 < h) (hβ₀ : β₀ ≤ 1 / 100) :
    (rea_101 p).real (Set.Ioc h (h * Real.exp β₀)) ≤ 1 / 100 := by
  rcases le_or_gt 0 β₀ with hβ | hβ
  · exact (measure_exp_interval_le p hh hβ).trans hβ₀
  · have hW : Set.Ioc h (h * Real.exp β₀) = ∅ := by
      refine Set.Ioc_eq_empty fun hlt => ?_
      have : Real.exp β₀ < 1 := (Real.exp_lt_exp.2 hβ).trans_eq Real.exp_zero
      nlinarith
    rw [hW]
    simp

theorem integer_count_scale_estimate (h_mem_156 : ∀ t, integer_count_condition β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (h_loc_7175 : η ≤ 1 / D) (p n : ℕ) [Fact p.Prime] (analytic_bound_of_normalizer_reduction : k ≤ n) :
    ∑ α ∈ Finset.range D, com_125.Cone.subspace_comparison p n (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α)
        (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η) ≤
      4 * k ∧
    ∀ α, integer_count_condition β₀ η k (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n) := by
  refine ⟨?_, fun α => FieldMeasureComparison_1.sign_order_grid_estimate f h_mem_156 hβ₀ hh hη hr hk β i hD h_loc_7175 n analytic_bound_of_normalizer_reduction α⟩
  classical
  have h_loc_18809 : MeasurableSet (Ari_102.Pri_101.ima_100 p) := by unfold Ari_102.Pri_101.ima_100; exact measurableSet_Ioo
  let F : ℕ → ℕ → ℝ → ℝ := fun α j μ =>
    ((com_125.mat_100 p ((slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j) μ : ℝ) -
      (com_125.mat_100 p (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η j) μ : ℝ)) ^ 2
  have h_loc_11894 : ∀ (g : ℝ → ℝ≥0) (μ : ℝ), (com_125.mat_100 p g μ : ℝ) = if μ ∈ Ari_102.Pri_101.ima_100 p then (g μ : ℝ) else 0 := by
    intro g μ
    by_cases hμ : μ ∈ Ari_102.Pri_101.ima_100 p <;> simp [com_125.mat_100, Set.indicator, hμ]
  have dimension_eq : ∀ α j μ, 0 ≤ F α j μ ∧ F α j μ ≤ 1 := by
    intro α j μ
    have ha := slice_le_one D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α j μ
    have hb := refined_interval_weight_le_one (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n) h η j μ
    have ha0 : (0 : ℝ) ≤ ((slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j μ : ℝ) := NNReal.coe_nonneg _
    have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) := NNReal.coe_nonneg _
    refine ⟨sq_nonneg _, ?_⟩
    simp only [F, h_loc_11894]
    split_ifs <;> nlinarith
  have h_measurable_52 : ∀ α j, Measurable (F α j) := by
    intro α j
    have h1 := ((measurable_sign_order_slice (h := h) (η := η) f β i D (64 * k) α j).indicator h_loc_18809)
    have h2 := ((measurable_concatenate_intervals_1 (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η j).indicator h_loc_18809)
    exact ((measurable_coe_nnreal_real.comp h1).sub (measurable_coe_nnreal_real.comp h2)).pow_const 2
  have h_loc_9390 : ∀ α j, Integrable (F α j) (rea_101 p) := fun α j =>
    Integrable.mono' (integrable_const (1 : ℝ)) (h_measurable_52 α j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (dimension_eq α j μ).1]; exact (dimension_eq α j μ).2)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ j, j < n → ∀ μ, ∑ α ∈ Finset.range D, F α j μ ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
    intro j hj μ
    refine le_trans (Finset.sum_le_sum fun α _ => ?_) (FieldMeasureComparison_1.integer_count_scale_estimate_1 f h_mem_156 hβ₀ hh hη hr hk β i hD h_loc_7175 n analytic_bound_of_normalizer_reduction hj μ)
    simp only [F, h_loc_11894]
    split_ifs
    · exact le_rfl
    · simp only [sub_zero, zero_pow two_ne_zero]; exact sq_nonneg _
  have hW := measure_exp_interval_le_one_hundredth (h := h) (β₀ := β₀) p hh hβ₀
  have h_loc_21141 : ∀ j, j < n → ∫ μ, (∑ α ∈ Finset.range D, F α j μ) ∂rea_101 p ≤
      (if j < k then 1 else 0) * (2 / 100) := by
    intro j hj
    have hg : (fun μ => 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0)) =
        if j < k then (Set.Ioc h (h * Real.exp β₀)).indicator (fun _ => (2 : ℝ)) else 0 := by
      funext μ
      by_cases hjk : j < k <;> by_cases hμ : μ ∈ Set.Ioc h (h * Real.exp β₀) <;> simp [hjk, hμ, Set.indicator]
    have h_integrable_21 : Integrable (fun μ => 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0))
        (rea_101 p) := by
      rw [hg]
      split_ifs
      · exact (integrable_const (2 : ℝ)).indicator measurableSet_Ioc
      · exact integrable_zero _ _ _
    refine (integral_mono (integrable_finset_sum _ fun α _ => h_loc_9390 α j) h_integrable_21 (exists_ad_nilpotent_eigenvector_of_row_pairings j hj)).trans ?_
    rw [hg]
    split_ifs
    · rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
      nlinarith
    · simp
  calc ∑ α ∈ Finset.range D, com_125.Cone.subspace_comparison p n (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α)
          (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η)
        = ∑ j ∈ Finset.range n, ∫ μ, (∑ α ∈ Finset.range D, F α j μ) ∂rea_101 p := by
          simp only [com_125.Cone.subspace_comparison]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finset_sum _ fun α _ => h_loc_9390 α j]
          rfl
      _ ≤ ∑ j ∈ Finset.range n, (if j < k then 1 else 0) * (2 / 100 : ℝ) :=
          Finset.sum_le_sum fun j hj => h_loc_21141 j (Finset.mem_range.1 hj)
      _ = ((Finset.range n).filter (· < k)).card * (2 / 100 : ℝ) := by
          rw [← Finset.sum_mul, Finset.sum_boole]
      _ ≤ k * (2 / 100 : ℝ) := by
          gcongr
          exact (Finset.card_le_card (t := Finset.range k) fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2).trans (Finset.card_range k).le
      _ ≤ 4 * k := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith

theorem exp_interval_length_mul (hh : 0 < h) (t : ℝ) : (h * Real.exp β₀ - h) * (t * 2 / h) = t * (2 * (Real.exp β₀ - 1)) := by
  field_simp

theorem scale_coordinate_estimate (h_mem_156 : ∀ t, integer_count_condition β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (h_loc_7175 : η ≤ 1 / D) (n : ℕ) (analytic_bound_of_normalizer_reduction : k ≤ n) :
    ∑ α ∈ Finset.range D, profile_scale (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h β₀ n ≤
      ∑ α ∈ Finset.range D,
        RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) η n 0
          (integer_scale_cutoff β₀ η) + 4 * k := by
  classical
  have h_le_1465 : ∀ α, 0 ≤ RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) η n 0 (integer_scale_cutoff β₀ η) := by
    intro α
    unfold RootEnumerationCertificate.wt
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k' _ => mul_nonneg (NNReal.coe_nonneg _) ?_
    have : Real.exp (k' * η) ≤ Real.exp ((k' + 1) * η) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rcases le_or_gt β₀ 0 with hβ | hβ
  · have hW : Set.Ioc h (h * Real.exp β₀) = ∅ := by
      refine Set.Ioc_eq_empty fun hlt => ?_
      have : Real.exp β₀ ≤ 1 := (Real.exp_le_exp.2 hβ).trans_eq Real.exp_zero
      nlinarith
    have h0 : ∀ α, profile_scale (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h β₀ n = 0 := fun α => by simp [profile_scale, hW]
    simp only [h0, Finset.sum_const_zero]
    have := Finset.sum_nonneg fun α (_ : α ∈ Finset.range D) => h_le_1465 α
    linarith
  have hst : ∀ α, profile_scale (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η) h β₀ n =
      RootEnumerationCertificate.wt (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) η n 0 (integer_scale_cutoff β₀ η) := fun α =>
    concatenated_weight_eq_cutoff _ hh hη hβ n fun j k' eva_108 => by
      refine (FieldMeasureComparison_1.sign_order_grid_estimate f h_mem_156 hβ₀ hh hη hr hk β i hD h_loc_7175 n analytic_bound_of_normalizer_reduction α).2 k' fun h0 => eva_108 ?_
      simp [RootEnumerationCertificate.exists_refined_invariant_approximation, h0]
  simp only [← hst]
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have noe_100 : ∀ g : ℝ → ℝ≥0, Measurable g → (∀ μ, (g μ : ℝ) ≤ 1) →
      Integrable (fun μ => (g μ : ℝ) / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := by
    intro g hg hg1
    refine Integrable.mono' (integrable_const (1 / h)) ((measurable_coe_nnreal_real.comp hg).div_const h).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) hh.le)]
    exact div_le_div_of_nonneg_right (hg1 μ) hh.le
  have hia : ∀ α j, Integrable (fun μ => ((slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j μ : ℝ) / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := fun α j =>
    noe_100 _ (measurable_sign_order_slice (h := h) (η := η) f β i D (64 * k) α j) (slice_le_one _ _ _ α j)
  have hib : ∀ α j, Integrable (fun μ => (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)
      (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := fun α j =>
    noe_100 _ (measurable_concatenate_intervals_1 _ h η j) (refined_interval_weight_le_one _ h η j)
  have hvol : volume.real (Set.Ioc h (h * Real.exp β₀)) = h * Real.exp β₀ - h :=
    Real.volume_real_Ioc_of_le (le_mul_of_one_le_right hh.le (Real.one_le_exp hβ.le))
  have h_loc_6251 : ∀ j, j < n → ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j μ : ℝ) / h) ≤
      (∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
        (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1)) := by
    intro j hjn
    have hc : Integrable (fun _ : ℝ => (if j < k then (1 : ℝ) else 0) * 2 / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) :=
      integrable_const _
    calc ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j μ : ℝ) / h)
        ≤ ∫ μ in Set.Ioc h (h * Real.exp β₀), ((∑ α ∈ Finset.range D,
            (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h) + (if j < k then (1 : ℝ) else 0) * 2 / h) := by
          refine integral_mono (integrable_finset_sum _ fun α _ => hia α j)
            ((integrable_finset_sum _ fun α _ => hib α j).add hc) fun μ => ?_
          have exists_ad_nilpotent_eigenvector_of_row_pairings := FieldMeasureComparison_1.bound_of_disjoint_prime_supports f h_mem_156 hβ₀ hh hη hr hk β i hD h_loc_7175 n analytic_bound_of_normalizer_reduction hjn μ
          have hind : 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0) ≤ (if j < k then (1 : ℝ) else 0) * 2 := by
            by_cases h1 : j < k
            · by_cases h2 : μ ∈ Set.Ioc h (h * Real.exp β₀) <;> simp [h1, h2]
            · simp [h1]
          simp only [← Finset.sum_div]
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hh.le
      _ = (∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D,
            (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
            (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1)) := by
          rw [integral_add (integrable_finset_sum _ fun α _ => hib α j) hc, setIntegral_const, hvol, smul_eq_mul]
          rw [exp_interval_length_mul hh]
  have h_loc_4200 : Real.exp β₀ ≤ 3 := by
    have := Real.exp_one_lt_d9
    have h1 : Real.exp β₀ ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    linarith
  have he1 : 1 ≤ Real.exp β₀ := Real.one_le_exp hβ.le
  calc ∑ α ∈ Finset.range D, profile_scale (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h β₀ n
      = ∑ j ∈ Finset.range n, ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) j μ : ℝ) / h) := by
        simp only [profile_scale]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum _ fun α _ => hia α j]
    _ ≤ ∑ j ∈ Finset.range n, ((∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D,
          (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
          (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1))) :=
        Finset.sum_le_sum fun j hj => h_loc_6251 j (Finset.mem_range.1 hj)
    _ = ∑ α ∈ Finset.range D, profile_scale (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η) h β₀ n +
          ((Finset.range n).filter (· < k)).card * (2 * (Real.exp β₀ - 1)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole]
        congr 1
        simp only [profile_scale]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum _ fun α _ => hib α j]
    _ ≤ ∑ α ∈ Finset.range D, profile_scale (RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (discretized_profile (slice D (64 * k) (indexed_sign_order (n := k) f h η r h β i) α) h η n)) h η) h β₀ n + 4 * k := by
        have hcard : (((Finset.range n).filter (· < k)).card : ℝ) ≤ k := by
          exact_mod_cast (Finset.card_le_card (t := Finset.range k) fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2).trans (Finset.card_range k).le
        have hc0 : (0 : ℝ) ≤ 2 * (Real.exp β₀ - 1) := by linarith
        have : (((Finset.range n).filter (· < k)).card : ℝ) * (2 * (Real.exp β₀ - 1)) ≤ k * 4 :=
          mul_le_mul hcard (by linarith) hc0 matrix_comparison_of_local_data
        linarith

end FiniteIndexData_1

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
