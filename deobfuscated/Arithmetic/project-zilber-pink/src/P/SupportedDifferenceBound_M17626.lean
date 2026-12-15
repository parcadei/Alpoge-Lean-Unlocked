module
public import P.WeightDifferencePositivePart_M86335

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal

namespace com_125.Field.IntegrableFunctions_7
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone weighted_atlas_transform com_125.Cone MeasureTheory

variable {p : ℕ} [Fact p.Prime] {n : ℕ} (N : Finset (OnePoint (ZMod p)))

theorem supported_difference_bound (hW : pri_102) {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {pair_indexed_matrix : ℝ} (h_le_3142 : 0 ≤ pair_indexed_matrix) (t : ℝ≥0)
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (0 ≤ μ ∧ μ ≤ pair_indexed_matrix) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (N.card : ℝ) * pri_101 p (com_125.mat_100 p fun μ => a m μ - c m μ) (com_125.mat_100 p fun μ => min t μ.toNNReal) -
        2 * t * pair_indexed_matrix ≤
      pri_101 p (com_125.mat_100 p (projective_family_weight N ((fun _ => a) - fun _ => c) m)) (com_125.mat_100 p fun μ => min t μ.toNNReal) := by
  have h_loc_18809 : ima_100 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := com_125.polynomial_map_family_condition.real_line_measure_finite (p := p)
  obtain ⟨B, hB⟩ := ha.2.1
  have h_le_331 : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  set k : ℝ := (N.card : ℝ) with h_arg_1200
  have matrix_comparison_of_local_data : 0 ≤ k := h_le_331.le
  have exc_101 : (0 : ℝ) ≤ t := t.2
  have hB0 : (0 : ℝ) ≤ B := B.2
  set d : ℝ → ℝ := fun μ => (a m μ : ℝ) - c m μ with h_arg_3825
  have hdm : Measurable d := ((ha.1 m).coe_nnreal_real).sub ((hc.1 m).coe_nnreal_real)
  have has_matrix_derivative_at_ratio : ∀ μ, 0 ≤ d μ := fun μ => sub_nonneg.2 (by exact_mod_cast hca μ)
  have h_loc_15222 : ∀ μ, d μ ≤ B := fun μ => by
    have h1 : (a m μ : ℝ) ≤ B := by exact_mod_cast hB m μ
    have h2 : (0 : ℝ) ≤ c m μ := (c m μ).2
    simp only [h_arg_3825]; linarith
  set f : ℝ → ℝ := fun μ => (com_125.mat_100 p (projective_family_weight N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
    (com_125.mat_100 p (fun μ => min t μ.toNNReal) μ : ℝ) with h_arg_5757
  set q : ℝ → ℝ := fun μ => (com_125.mat_100 p (fun μ => a m μ - c m μ) μ : ℝ) *
    (com_125.mat_100 p (fun μ => min t μ.toNNReal) μ : ℝ) with h_arg_1052
  set g : ℝ → ℝ := (Set.Icc 0 pair_indexed_matrix ∩ Set.Ioo 1 (p : ℝ)).indicator (fun μ => 2 * (t : ℝ) * μ) with h_arg_11927
  have hpf : pri_101 p (com_125.mat_100 p (projective_family_weight N ((fun _ => a) - fun _ => c) m)) (com_125.mat_100 p fun μ => min t μ.toNNReal) =
      ∫ μ, f μ ∂rea_101 p := by simp only [pri_101, h_arg_5757]
  have hpq : pri_101 p (com_125.mat_100 p fun μ => a m μ - c m μ) (com_125.mat_100 p fun μ => min t μ.toNNReal) =
      ∫ μ, q μ ∂rea_101 p := by simp only [pri_101, h_arg_1052]
  have weight_difference_bound : ∀ μ, (projective_family_weight N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := fun μ => by
    rw [ResidueIntegration_4.weight_difference_positive_part, NNReal.coe_sub (hca μ)]
  have hfr : ∀ μ, f μ = (Set.Ioo 1 (p : ℝ)).indicator
      (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min (t : ℝ) μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ ima_100 p := h_loc_18809 ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [h_arg_5757, com_125.mat_100, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ hμ0.le]
      rw [weight_difference_bound μ]
    · have hμ' : μ ∉ ima_100 p := h_loc_18809 ▸ hμ
      simp only [h_arg_5757, com_125.mat_100, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have hqr : ∀ μ, q μ = (Set.Ioo 1 (p : ℝ)).indicator (fun μ => d μ * min (t : ℝ) μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ ima_100 p := h_loc_18809 ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [h_arg_1052, h_arg_3825, com_125.mat_100, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ hμ0.le, NNReal.coe_sub (hca μ)]
    · have hμ' : μ ∉ ima_100 p := h_loc_18809 ▸ hμ
      simp only [h_arg_1052, com_125.mat_100, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have hfg : ∀ μ, k * q μ - g μ ≤ f μ := by
    intro μ
    rw [hfr μ, hqr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ]
      have hmt : min (t : ℝ) μ ≤ t := min_le_left _ _
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min exc_101 hμ0.le
      have hg0 : 0 ≤ g μ := by
        simp only [h_arg_11927]
        exact Set.indicator_nonneg (fun x hx => mul_nonneg (mul_nonneg (by norm_num) exc_101)
          (by linarith [hx.2.1])) μ
      by_cases h0 : d μ = 0
      · have h1 := mul_nonneg (le_max_right (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0) hm0
        have h2 : k * (d μ * min (t : ℝ) μ) = 0 := by rw [h0]; ring
        linarith
      · obtain ⟨⟨h_arg_5238, hμB⟩, h2, h3⟩ := hd μ h0
        change 2 * μ / k ≤ d μ at h2
        change d μ ≤ μ at h3
        have entry_bound_and_exists_pullback : 2 * μ ≤ k * d μ := by
          rw [div_le_iff₀ h_le_331] at h2; linarith
        rw [min_eq_left h3, max_eq_left (by linarith)]
        have h_loc_6259 : g μ = 2 * t * μ := by
          simp only [h_arg_11927]; exact Set.indicator_of_mem
            (show μ ∈ Set.Icc 0 pair_indexed_matrix ∩ Set.Ioo 1 (p : ℝ) from ⟨⟨h_arg_5238, hμB⟩, hμ⟩) _
        rw [h_loc_6259]
        nlinarith [mul_le_mul_of_nonneg_left hmt hμ0.le]
    · rw [Set.indicator_of_notMem hμ, Set.indicator_of_notMem hμ]
      have hg : g μ = 0 := by
        simp only [h_arg_11927]; exact Set.indicator_of_notMem (fun hm => hμ hm.2) _
      rw [hg]; simp
  have stable_subspace_of_commuting_span : Measurable fun μ : ℝ => min (t : ℝ) μ := measurable_const.min measurable_id
  have hfi : Integrable f (rea_101 p) := by
    have hmeas : Measurable fun μ => (Set.Ioo 1 (p : ℝ)).indicator
        (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min (t : ℝ) μ) μ := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      refine Measurable.mul ?_ stable_subspace_of_commuting_span
      exact ((measurable_const.mul ((measurable_const.mul (hdm.min measurable_id)).sub hdm)).sub
        (measurable_const.mul measurable_id)).max measurable_const
    refine Integrable.of_bound
      (hmeas.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun μ => (hfr μ).symm))
      (k * B * t) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs]
      have h0 : 0 ≤ max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := le_max_right _ _
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min exc_101 hμ0.le
      rw [abs_of_nonneg (mul_nonneg h0 hm0)]
      have h1 : max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 ≤ k * B := by
        refine max_le ?_ (by positivity)
        have h2 : 2 * min (d μ) μ - d μ ≤ B := by
          have := h_loc_15222 μ; have : min (d μ) μ ≤ d μ := min_le_left _ _
          linarith
        have := mul_le_mul_of_nonneg_left h2 matrix_comparison_of_local_data
        linarith
      exact mul_le_mul h1 (min_le_left _ _) hm0 (by positivity)
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have h_mem_1918 : Integrable q (rea_101 p) := by
    refine Integrable.of_bound ((((hdm.mul stable_subspace_of_commuting_span).indicator measurableSet_Ioo).aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun μ => (hqr μ).symm)) (B * t) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hqr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      have hm0 : 0 ≤ min (t : ℝ) μ := le_min exc_101 hμ0.le
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (has_matrix_derivative_at_ratio μ) hm0)]
      exact mul_le_mul (h_loc_15222 μ) (min_le_left _ _) hm0 hB0
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hgi : Integrable g (rea_101 p) := by
    refine Integrable.of_bound ((measurable_const.mul measurable_id).indicator
      (measurableSet_Icc.inter measurableSet_Ioo)).aestronglyMeasurable (2 * t * pair_indexed_matrix)
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [h_arg_11927]
    by_cases hμ : μ ∈ Set.Icc 0 pair_indexed_matrix ∩ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hμ.1.1])]
      nlinarith [hμ.1.2, hμ.1.1]
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hg2 : ∫ μ, g μ ∂rea_101 p ≤ 2 * t * pair_indexed_matrix := by
    have h_mem_816 : ∀ μ, g μ ≠ 0 → 1 < μ ∧ μ < p := fun μ eva_108 => by
      by_contra hc'
      exact eva_108 (by
        simp only [h_arg_11927]
        exact Set.indicator_of_notMem
          (show μ ∉ Set.Icc 0 pair_indexed_matrix ∩ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm.2) _)
    rw [integral_real_line_eq_mellin h_mem_816]
    have : ∫ μ in Set.Ioi (0 : ℝ), g μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc 0 pair_indexed_matrix ∩ Set.Ioo 1 (p : ℝ)).indicator (fun _ => 2 * (t : ℝ)) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [h_arg_11927]
      by_cases hm : μ ∈ Set.Icc 0 pair_indexed_matrix ∩ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator (measurableSet_Icc.inter measurableSet_Ioo), setIntegral_const,
      smul_eq_mul]
    have hsub : Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 pair_indexed_matrix ∩ Set.Ioo 1 (p : ℝ)) ⊆ Set.Icc 0 pair_indexed_matrix := fun x hx => hx.2.1
    have hmono : volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 pair_indexed_matrix ∩ Set.Ioo 1 (p : ℝ))) ≤ pair_indexed_matrix - 0 := by
      calc _ ≤ volume.real (Set.Icc 0 pair_indexed_matrix) := measureReal_mono hsub measure_Icc_lt_top.ne
        _ = pair_indexed_matrix - 0 := Real.volume_real_Icc_of_le h_le_3142
    have hnn : 0 ≤ volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc 0 pair_indexed_matrix ∩ Set.Ioo 1 (p : ℝ))) := measureReal_nonneg
    nlinarith
  have hmono : ∫ μ, (k * q μ - g μ) ∂rea_101 p ≤ ∫ μ, f μ ∂rea_101 p :=
    integral_mono ((h_mem_1918.const_mul k).sub hgi) hfi fun μ => hfg μ
  rw [integral_sub (h_mem_1918.const_mul k) hgi, integral_const_mul] at hmono
  rw [hpf, hpq]
  linarith

end com_125.Field.IntegrableFunctions_7

namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone weighted_atlas_transform com_125.Cone

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {T pair_indexed_matrix : ℝ}

theorem dominated_weight_estimate (hW : pri_102) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) {a c : ℕ → ℝ → ℝ≥0}
    (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (h_lt_297 : ∀ m μ, (a m μ : ℝ) ≤ pair_indexed_matrix)
    (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card)
    (weight_difference_bound : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      μ ≤ pair_indexed_matrix ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ pair_indexed_matrix) :
    N.card * (t * paired_integrals_eq_diagonal p n c + ∑ m ∈ Finset.range n,
        pri_101 p (com_125.mat_100 p fun μ => a m μ - c m μ) (com_125.mat_100 p fun μ => min t μ.toNNReal)) - 50 * pair_indexed_matrix ^ 2 * T ^ 2 ≤
      t * paired_integrals_eq_diagonal p n (aggregate_projective_profiles N (fun _ => a) fun _ => c) +
        ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (projective_family_weight N ((fun _ => a) - fun _ => c) m))
          (com_125.mat_100 p fun μ => min t μ.toNNReal) -
        3 * t * projective_weight_sum_1 p n N (fun _ => a) (fun _ => c) / (N.card - 2) := by
  have prime_measure_eq_4 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  set k : ℝ := (N.card : ℝ) with h_arg_1200
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have h_le_3142 : 0 ≤ pair_indexed_matrix := le_trans (a 0 0).2 (h_lt_297 0 0)
  have exc_101 : (0 : ℝ) ≤ t := t.2
  have hd : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (0 ≤ μ ∧ μ ≤ pair_indexed_matrix) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ := by
    intro m μ h0
    obtain ⟨h1, h2, h3⟩ := weight_difference_bound m μ h0
    have h4 : (0 : ℝ) ≤ (a m μ : ℝ) - c m μ := sub_nonneg.2 (by exact_mod_cast hca m μ)
    exact ⟨⟨le_trans h4 h3, h1⟩, h2, h3⟩
  have hC : k * paired_integrals_eq_diagonal p n c ≤ paired_integrals_eq_diagonal p n (aggregate_projective_profiles N (fun _ => a) fun _ => c) := by
    refine ResidueIntegration_4.projective_gap_of_pointwise_gap N hW ha hc (fun i μ _ => hint i μ) hk fun m μ _ => ?_
    by_cases h0 : (a m μ : ℝ) - c m μ = 0
    · left; exact_mod_cast (sub_eq_zero.1 h0)
    · right; exact (weight_difference_bound m μ h0).2
  have h_loc_18941 : (t : ℝ) * (k * paired_integrals_eq_diagonal p n c) ≤ t * paired_integrals_eq_diagonal p n (aggregate_projective_profiles N (fun _ => a) fun _ => c) :=
    mul_le_mul_of_nonneg_left hC exc_101
  have hP : k * ∑ m ∈ Finset.range n,
        pri_101 p (com_125.mat_100 p fun μ => a m μ - c m μ) (com_125.mat_100 p fun μ => min t μ.toNNReal) - 2 * n * t * pair_indexed_matrix ≤
      ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (projective_family_weight N ((fun _ => a) - fun _ => c) m))
        (com_125.mat_100 p fun μ => min t μ.toNNReal) := by
    have h1 : ∀ m ∈ Finset.range n,
        k * pri_101 p (com_125.mat_100 p fun μ => a m μ - c m μ) (com_125.mat_100 p fun μ => min t μ.toNNReal) - 2 * t * pair_indexed_matrix ≤
          pri_101 p (com_125.mat_100 p (projective_family_weight N ((fun _ => a) - fun _ => c) m)) (com_125.mat_100 p fun μ => min t μ.toNNReal) :=
      fun m _ => IntegrableFunctions_7.supported_difference_bound N hW ha hc m (hca m) hk h_le_3142 t (hd m)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    linarith
  have h_le_7154 : (1 : ℝ) / 2 ≤ Real.log p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have := Real.log_le_log (by norm_num) hp2
    linarith [Real.log_two_gt_d9]
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_le_4595 : (n : ℝ) ≤ 2 * T := by nlinarith
  have hG : projective_weight_sum_1 p n N (fun _ => a) (fun _ => c) ≤ k * pair_indexed_matrix * T := by
    have h1 : ∀ m ∈ Finset.range n, prime_profile_value p (com_125.mat_100 p (projective_family_weight N ((fun _ => a) - fun _ => c) m)) ≤
        k * pair_indexed_matrix * Real.log p :=
      fun m _ => ResidueIntegration_4.difference_support_and_gap N hW m (hca m) hk (hd m) (fun μ => h_lt_297 m μ)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (n : ℝ) * (k * pair_indexed_matrix * Real.log p) ≤ k * pair_indexed_matrix * T := by
      have : 0 ≤ k * pair_indexed_matrix := by positivity
      nlinarith
    simp only [projective_weight_sum_1]
    linarith
  have hG' : 3 * t * projective_weight_sum_1 p n N (fun _ => a) (fun _ => c) / (k - 2) ≤ 9 * pair_indexed_matrix ^ 2 * T := by
    have valuation_condition_of_analytic_hypotheses : 0 < k - 2 := by linarith
    rw [div_le_iff₀ valuation_condition_of_analytic_hypotheses]
    have h1 : 3 * (t : ℝ) * projective_weight_sum_1 p n N (fun _ => a) (fun _ => c) ≤ 3 * t * (k * pair_indexed_matrix * T) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    have h2 : (t : ℝ) * pair_indexed_matrix ≤ pair_indexed_matrix ^ 2 := by nlinarith
    have adj_101 : 0 ≤ T := by linarith
    have h3 : 3 * (t : ℝ) * (k * pair_indexed_matrix * T) ≤ 9 * pair_indexed_matrix ^ 2 * T * (k - 2) := by
      have : 3 * (t : ℝ) * (k * pair_indexed_matrix * T) = 3 * k * T * (t * pair_indexed_matrix) := by ring
      rw [this]
      have h4 : 3 * k * T * ((t : ℝ) * pair_indexed_matrix) ≤ 3 * k * T * pair_indexed_matrix ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 3 * k * T * pair_indexed_matrix ^ 2 ≤ 9 * pair_indexed_matrix ^ 2 * T * (k - 2) := by
        have : 0 ≤ pair_indexed_matrix ^ 2 * T := by positivity
        nlinarith
      linarith
    linarith
  have hnB : 2 * n * t * pair_indexed_matrix ≤ 4 * pair_indexed_matrix ^ 2 * T := by
    have h1 : (t : ℝ) * pair_indexed_matrix ≤ pair_indexed_matrix ^ 2 := by nlinarith
    have h2 : 2 * (n : ℝ) * ((t : ℝ) * pair_indexed_matrix) ≤ 2 * n * pair_indexed_matrix ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * (n : ℝ) * pair_indexed_matrix ^ 2 ≤ 2 * (2 * T) * pair_indexed_matrix ^ 2 := by
      have : 0 ≤ pair_indexed_matrix ^ 2 := by positivity
      nlinarith
    nlinarith
  have h_loc_10516 : 13 * pair_indexed_matrix ^ 2 * T ≤ 50 * pair_indexed_matrix ^ 2 * T ^ 2 := by
    have : 0 ≤ pair_indexed_matrix ^ 2 := by positivity
    have : T ≤ T ^ 2 := by nlinarith
    nlinarith
  linarith

end com_125.Field
