module

public import P.ProjectiveWeightedValue_M69870
public import P.ProjectivePairVanishing_M65303
public import P.AggregateProfileBound_M90746
public import P.InvariantPairPrimeApproximation_M04327
public import P.RealLineMeasureFinite_M84783
public import P.DenMulMatrixEqOne_M29024

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.ResidueIntegration_4
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}
  {n : ℕ} {T pair_indexed_matrix lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

omit [Fact p.Prime] in
open com_125.Cone in
theorem weight_difference_positive_part (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    (projective_family_weight N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max ((N.card : ℝ) * (2 * min ((a m μ - c m μ : ℝ≥0) : ℝ) μ - (a m μ - c m μ : ℝ≥0)) - 2 * μ) 0 := by
  simp only [projective_family_weight, Pi.sub_apply, Finset.sum_const, nsmul_eq_mul, Real.coe_toNNReal']

omit [Fact p.Prime] in
open com_125.Cone in
theorem profile_difference_comparison_1 (a c : ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (hca : c m μ ≤ a m μ)
    (hk : 3 ≤ N.card) {lo hi : ℝ}
    (hd : (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (projective_family_weight N ((fun _ => a) - fun _ => c) m μ : ℝ) ≤ N.card * ((a m μ : ℝ) - c m μ) ∧
      N.card * ((a m μ : ℝ) - c m μ) * μ - (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ ≤
        (projective_family_weight N ((fun _ => a) - fun _ => c) m μ : ℝ) * min hi μ := by
  rw [weight_difference_positive_part]
  have hsub : ((a m μ - c m μ : ℝ≥0) : ℝ) = (a m μ : ℝ) - c m μ := NNReal.coe_sub hca
  rw [hsub]
  have matrix_comparison_of_local_data : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  by_cases h0 : (a m μ : ℝ) - c m μ = 0
  · rw [h0]
    have hind : 0 ≤ (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ := by
      by_cases hm : μ ∈ Set.Icc lo hi
      · rw [Set.indicator_of_mem hm]
        have : 0 ≤ hi := le_trans hμ.le hm.2
        positivity
      · rw [Set.indicator_of_notMem hm]
    have stable_subspace_of_commuting_span : min (0 : ℝ) μ = 0 := min_eq_left hμ.le
    rw [stable_subspace_of_commuting_span]
    constructor
    · simp only [mul_zero, sub_zero, zero_sub]
      simp [max_eq_right (by linarith : -(2 * μ) ≤ 0)]
    · have : max ((N.card : ℝ) * (2 * 0 - 0) - 2 * μ) 0 = 0 := by
        simp only [mul_zero, sub_zero, zero_sub]; exact max_eq_right (by linarith)
      rw [this]; simp only [mul_zero, zero_mul, zero_sub]; linarith
  · obtain ⟨⟨hlo, hhi⟩, h2, h3⟩ := hd h0
    have stable_subspace_of_commuting_span : min ((a m μ : ℝ) - c m μ) μ = (a m μ : ℝ) - c m μ := min_eq_left h3
    rw [stable_subspace_of_commuting_span]
    have entry_bound_and_exists_pullback : 2 * μ ≤ (N.card : ℝ) * ((a m μ : ℝ) - c m μ) := by
      rw [div_le_iff₀ matrix_comparison_of_local_data] at h2; linarith
    have hmax : max ((N.card : ℝ) * (2 * ((a m μ : ℝ) - c m μ) - ((a m μ : ℝ) - c m μ)) - 2 * μ) 0 =
        (N.card : ℝ) * ((a m μ : ℝ) - c m μ) - 2 * μ := by
      rw [max_eq_left] <;> nlinarith
    rw [hmax, Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from ⟨hlo, hhi⟩), min_eq_right hhi]
    constructor
    · linarith
    · nlinarith

open com_125.Cone Ari_102.Pri_101 MeasureTheory in
theorem profile_comparison_of_bounded_support (hW : pri_102) {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi)
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) :
    (N.card : ℝ) * (∫ μ in ima_100 p, ((a m μ : ℝ) - c m μ)) - 2 * hi ^ 2 ≤
      pri_101 p (com_125.mat_100 p (projective_family_weight N ((fun _ => a) - fun _ => c) m)) (com_125.mat_100 p fun μ => min hi.toNNReal μ.toNNReal) := by
  have h_loc_18809 : ima_100 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := com_125.polynomial_map_family_condition.real_line_measure_finite (p := p)
  have hlt_200 : 0 < hi := lt_of_lt_of_le hlo hlh
  obtain ⟨B, hB⟩ := ha.2.1
  set k : ℝ := (N.card : ℝ) with h_arg_1200
  have matrix_comparison_of_local_data : 0 ≤ k := by positivity
  set d : ℝ → ℝ := fun μ => (a m μ : ℝ) - c m μ with h_arg_3825
  have hdm : Measurable d := ((ha.1 m).coe_nnreal_real).sub ((hc.1 m).coe_nnreal_real)
  have has_matrix_derivative_at_ratio : ∀ μ, 0 ≤ d μ := fun μ => sub_nonneg.2 (by exact_mod_cast hca μ)
  have h_loc_15222 : ∀ μ, d μ ≤ B := fun μ => by
    have h1 : (a m μ : ℝ) ≤ B := by exact_mod_cast hB m μ
    have h2 : (0 : ℝ) ≤ c m μ := (c m μ).2
    simp only [h_arg_3825]; linarith
  set f : ℝ → ℝ := fun μ => (com_125.mat_100 p (projective_family_weight N ((fun _ => a) - fun _ => c) m) μ : ℝ) *
    (com_125.mat_100 p (fun μ => min hi.toNNReal μ.toNNReal) μ : ℝ) with h_arg_5757
  set g1 : ℝ → ℝ := (Set.Ioo 1 (p : ℝ)).indicator (fun μ => k * d μ * μ) with h_arg_6155
  set g2 : ℝ → ℝ := (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)).indicator (fun μ => 2 * hi * μ) with h_arg_12255
  have h_le_5261 : pri_101 p (com_125.mat_100 p (projective_family_weight N ((fun _ => a) - fun _ => c) m)) (com_125.mat_100 p fun μ => min hi.toNNReal μ.toNNReal) =
      ∫ μ, f μ ∂rea_101 p := by
    simp only [pri_101, h_arg_5757]
  have weight_difference_bound : ∀ μ, 0 < μ → (projective_family_weight N ((fun _ => a) - fun _ => c) m μ : ℝ) =
      max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := fun μ _ => by
    rw [weight_difference_positive_part, NNReal.coe_sub (hca μ)]
  have hfr : ∀ μ, f μ = (Set.Ioo 1 (p : ℝ)).indicator
      (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ) μ := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ ima_100 p := h_loc_18809 ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      simp only [h_arg_5757, com_125.mat_100, Set.indicator_of_mem hμ', Set.indicator_of_mem hμ, NNReal.coe_min,
        Real.coe_toNNReal _ hlt_200.le, Real.coe_toNNReal _ hμ0.le]
      rw [weight_difference_bound μ hμ0]
    · have hμ' : μ ∉ ima_100 p := h_loc_18809 ▸ hμ
      simp only [h_arg_5757, com_125.mat_100, Set.indicator_of_notMem hμ', Set.indicator_of_notMem hμ, NNReal.coe_zero,
        zero_mul]
  have h_cont_24 : ∀ μ, 0 < μ → max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 ≤ k * d μ := by
    intro μ hμ0
    have := (profile_difference_comparison_1 N a c m hμ0 (hca μ) hk (hd μ)).1
    rw [weight_difference_bound μ hμ0] at this; exact this
  have hfg : ∀ μ, g1 μ - g2 μ ≤ f μ := by
    intro μ
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      have h2 := (profile_difference_comparison_1 N a c m hμ0 (hca μ) hk (hd μ)).2
      rw [weight_difference_bound μ hμ0] at h2
      have hg2 : g2 μ = (Set.Icc lo hi).indicator (fun μ => 2 * hi * μ) μ := by
        simp only [h_arg_12255]
        by_cases hI : μ ∈ Set.Icc lo hi
        · rw [Set.indicator_of_mem hI, Set.indicator_of_mem (show μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ) from ⟨hI, hμ⟩)]
        · rw [Set.indicator_of_notMem hI,
            Set.indicator_of_notMem (fun (h : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) => hI h.1)]
      rw [hg2, Set.indicator_of_mem hμ]
      simp only [h_arg_6155, Set.indicator_of_mem hμ]
      exact h2
    · simp only [h_arg_6155, h_arg_12255, Set.indicator_of_notMem hμ,
        Set.indicator_of_notMem (fun (h : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) => hμ h.2)]
      simp
  have h_integrable_42 : Integrable g1 (rea_101 p) := by
    refine Integrable.of_bound (((measurable_const.mul hdm).mul measurable_id).indicator
      measurableSet_Ioo).aestronglyMeasurable (k * B * p) (Filter.Eventually.of_forall fun μ => ?_)
    simp only [h_arg_6155]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by
        have := has_matrix_derivative_at_ratio μ; have : (0 : ℝ) ≤ μ := le_of_lt (lt_trans zero_lt_one hμ.1); positivity)]
      have hB0 : (0 : ℝ) ≤ B := B.2
      have := h_loc_15222 μ
      have h1 : k * d μ ≤ k * B := mul_le_mul_of_nonneg_left this matrix_comparison_of_local_data
      have h2 : 0 ≤ k * d μ := mul_nonneg matrix_comparison_of_local_data (has_matrix_derivative_at_ratio μ)
      nlinarith [hμ.1, hμ.2]
    · rw [Set.indicator_of_notMem hμ, norm_zero]
      have hB0 : (0 : ℝ) ≤ B := B.2
      positivity
  have h_integrable_44 : Integrable g2 (rea_101 p) := by
    refine Integrable.of_bound ((measurable_const.mul measurable_id).indicator
      (measurableSet_Icc.inter measurableSet_Ioo)).aestronglyMeasurable (2 * hi * hi)
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [h_arg_12255]
    by_cases hμ : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)
    · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hμ.1.1])]
      nlinarith [hμ.1.2, hμ.1.1]
    · rw [Set.indicator_of_notMem hμ, norm_zero]; positivity
  have hfi : Integrable f (rea_101 p) := by
    have hmeas : Measurable fun μ => (Set.Ioo 1 (p : ℝ)).indicator
        (fun μ => max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ) μ := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      refine Measurable.mul ?_ (measurable_const.min measurable_id)
      exact ((measurable_const.mul ((measurable_const.mul (hdm.min measurable_id)).sub hdm)).sub
        (measurable_const.mul measurable_id)).max measurable_const
    refine Integrable.of_bound (hmeas.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun μ => (hfr μ).symm))
      (k * B * hi) (Filter.Eventually.of_forall fun μ => ?_)
    rw [hfr μ]
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [Set.indicator_of_mem hμ, Real.norm_eq_abs]
      have h0 : 0 ≤ max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 := le_max_right _ _
      have hm0 : 0 ≤ min hi μ := le_min hlt_200.le hμ0.le
      rw [abs_of_nonneg (mul_nonneg h0 hm0)]
      have h1 := h_cont_24 μ hμ0
      have h2 : k * d μ ≤ k * B := mul_le_mul_of_nonneg_left (h_loc_15222 μ) matrix_comparison_of_local_data
      have h3 : min hi μ ≤ hi := min_le_left _ _
      calc max (k * (2 * min (d μ) μ - d μ) - 2 * μ) 0 * min hi μ ≤ (k * B) * hi :=
            mul_le_mul (h1.trans h2) h3 hm0 (by have : (0 : ℝ) ≤ B := B.2; positivity)
        _ = k * B * hi := rfl
    · rw [Set.indicator_of_notMem hμ, norm_zero]
      have : (0 : ℝ) ≤ B := B.2
      positivity
  have h_lt_1277 : ∀ μ, g1 μ ≠ 0 → 1 < μ ∧ μ < p := fun μ h => by
    by_contra hc'
    exact h (by simp only [h_arg_6155]; exact Set.indicator_of_notMem (show μ ∉ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm) _)
  have h1 : ∫ μ, g1 μ ∂rea_101 p = k * ∫ μ in ima_100 p, d μ := by
    rw [integral_real_line_eq_mellin h_lt_1277]
    have : ∫ μ in Set.Ioi (0 : ℝ), g1 μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioo 1 (p : ℝ)).indicator (fun μ => k * d μ) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [h_arg_6155]
      by_cases hm : μ ∈ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 (show Set.Ioo 1 (p : ℝ) ⊆ Set.Ioi 0 from fun x hx => lt_trans zero_lt_one hx.1), h_loc_18809,
      integral_const_mul]
  have h2 : ∫ μ, g2 μ ∂rea_101 p ≤ 2 * hi ^ 2 := by
    have h_lt_210 : ∀ μ, g2 μ ≠ 0 → 1 < μ ∧ μ < p := fun μ h => by
      by_contra hc'
      exact h (by
        simp only [h_arg_12255]
        exact Set.indicator_of_notMem (show μ ∉ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ) from fun hm => hc' hm.2) _)
    rw [integral_real_line_eq_mellin h_lt_210]
    have : ∫ μ in Set.Ioi (0 : ℝ), g2 μ / μ =
        ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)).indicator (fun _ => 2 * hi) μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      simp only [h_arg_12255]
      by_cases hm : μ ∈ Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
        field_simp
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_div]
    rw [this, setIntegral_indicator (measurableSet_Icc.inter measurableSet_Ioo), setIntegral_const, smul_eq_mul]
    have hsub : Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ)) ⊆ Set.Icc lo hi := fun x hx => hx.2.1
    have hmono : volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ))) ≤ hi - lo := by
      calc _ ≤ volume.real (Set.Icc lo hi) := measureReal_mono hsub measure_Icc_lt_top.ne
        _ = hi - lo := Real.volume_real_Icc_of_le hlh
    have hnn : 0 ≤ volume.real (Set.Ioi (0 : ℝ) ∩ (Set.Icc lo hi ∩ Set.Ioo 1 (p : ℝ))) := measureReal_nonneg
    nlinarith
  calc k * (∫ μ in ima_100 p, d μ) - 2 * hi ^ 2 ≤ ∫ μ, g1 μ ∂rea_101 p - ∫ μ, g2 μ ∂rea_101 p := by
        rw [h1]; exact sub_le_sub_left h2 _
    _ = ∫ μ, (g1 μ - g2 μ) ∂rea_101 p := (integral_sub h_integrable_42 h_integrable_44).symm
    _ ≤ ∫ μ, f μ ∂rea_101 p := integral_mono (h_integrable_42.sub h_integrable_44) hfi fun μ => hfg μ
    _ = _ := h_le_5261.symm

open com_125.Cone Ari_102.Pri_101 MeasureTheory in
theorem difference_support_and_gap (hW : pri_102) {a c : ℕ → ℝ → ℝ≥0} (m : ℕ)
    (hca : ∀ μ, c m μ ≤ a m μ) (hk : 3 ≤ N.card) {lo hi pair_indexed_matrix : ℝ}
    (hd : ∀ μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ) (weight_le : ∀ μ, (a m μ : ℝ) ≤ pair_indexed_matrix) :
    prime_profile_value p (com_125.mat_100 p (projective_family_weight N ((fun _ => a) - fun _ => c) m)) ≤ N.card * pair_indexed_matrix * Real.log p := by
  have h_loc_18809 : ima_100 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have := com_125.polynomial_map_family_condition.real_line_measure_finite (p := p)
  have h_le_3142 : 0 ≤ pair_indexed_matrix := le_trans (a m 0).2 (weight_le 0)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ μ, (com_125.mat_100 p (projective_family_weight N ((fun _ => a) - fun _ => c) m) μ : ℝ) ≤ N.card * pair_indexed_matrix := by
    intro μ
    by_cases hμ : μ ∈ Set.Ioo 1 (p : ℝ)
    · have hμ' : μ ∈ ima_100 p := h_loc_18809 ▸ hμ
      have hμ0 : 0 < μ := lt_trans zero_lt_one hμ.1
      rw [com_125.mat_100, Set.indicator_of_mem hμ']
      have h1 := (profile_difference_comparison_1 N a c m hμ0 (hca μ) hk (hd μ)).1
      have h2 : (a m μ : ℝ) - c m μ ≤ pair_indexed_matrix := by
        have := weight_le μ; have : (0 : ℝ) ≤ c m μ := (c m μ).2; linarith
      have h3 : (N.card : ℝ) * ((a m μ : ℝ) - c m μ) ≤ N.card * pair_indexed_matrix :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    · have hμ' : μ ∉ ima_100 p := h_loc_18809 ▸ hμ
      rw [com_125.mat_100, Set.indicator_of_notMem hμ', NNReal.coe_zero]
      positivity
  calc prime_profile_value p (com_125.mat_100 p (projective_family_weight N ((fun _ => a) - fun _ => c) m))
      ≤ ∫ _, (N.card * pair_indexed_matrix : ℝ) ∂rea_101 p :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall exists_ad_nilpotent_eigenvector_of_row_pairings)
    _ = N.card * pair_indexed_matrix * Real.log p := by
        rw [integral_const, smul_eq_mul, com_125.polynomial_map_family_condition.real_line_measure_univ_1]; ring

open com_125.Cone Ari_102.Pri_101 MeasureTheory in
theorem projective_gap_of_pointwise_gap (hW : pri_102) {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (hac : ∀ i, ∀ μ ∈ ima_100 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ ima_100 p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)) :
    (N.card : ℝ) * paired_integrals_eq_diagonal p n c ≤ paired_integrals_eq_diagonal p n (aggregate_projective_profiles N (fun _ => a) fun _ => c) := by
  obtain ⟨-, hC⟩ := prime_measure_profile_comparison (N := N) hW ha hc hac hk hd
  have h_loc_16681 : nonnegative_function_family_bound n (aggregate_projective_profiles N (fun _ => a) fun _ => c) :=
    aggregate_profile_bound hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  simp only [Cone.paired_integrals_eq_diagonal, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [prime_profile_value]
  rw [← integral_const_mul]
  refine integral_mono ((section_lifting_of_interpolation (residue_comparison_of_bound hc i).1).const_mul _) (section_lifting_of_interpolation (residue_comparison_of_bound h_loc_16681 i).1) fun μ => ?_
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
    rw [(hC i μ hμ).2]
    push_cast
    have : (0 : ℝ) ≤ combined_scale_bound N.card a c i μ := NNReal.coe_nonneg _
    have : (0 : ℝ) ≤ N.card := by positivity
    nlinarith
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ]

open Classical com_125.Cone Ari_102.Pri_101 in
theorem interlaced_weight_comparison (hW : pri_102) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hb : ∀ α, nonnegative_function_family_bound n (b α)) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (hk : 3 ≤ N.card)
    (weight_difference_bound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ pair_indexed_matrix) :
    2 * N.card * (hi * prime_family_estimate_2 p n (fun b' : σ₁ => b (some (.inr b'))) + projective_profile_pairing p n (b none) (b (some (.inr j)))) -
        100 * pair_indexed_matrix ^ 2 * T ^ 2 ≤
      2 * (hi.toNNReal * paired_integrals_eq_diagonal p n (aggregate_projective_profiles N (fun _ => b none) fun _ => b (some (.inr j))) +
          ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (projective_family_weight N ((fun _ => b none) - fun _ => b (some (.inr j))) m))
            (com_125.mat_100 p fun μ => min hi.toNNReal μ.toNNReal) +
          N.card * hi.toNNReal * ∑ b' ∈ Finset.univ.filter (· ≠ j), paired_integrals_eq_diagonal p n (b (some (.inr b'))) -
          3 * hi.toNNReal * projective_weight_sum_1 p n N (fun _ => b none) (fun _ => b (some (.inr j))) / (N.card - 2)) := by
  set a := b none with h_loc_17518
  set c := b (some (.inr j)) with h_arg_12545
  have ha := hb none
  have hc := hb (some (.inr j))
  have hlt_200 : 0 < hi := lt_of_lt_of_le hlo hlh
  have h_le_3142 : 0 ≤ pair_indexed_matrix := le_trans hlt_200.le hhi
  have ht : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hlt_200.le
  rw [ht]
  have prime_measure_eq_4 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  set k : ℝ := (N.card : ℝ) with h_arg_1200
  have hca : ∀ m μ, c m μ ≤ a m μ := fun m μ => (hint m μ).1
  have hd : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧
      (a m μ : ℝ) - c m μ ≤ μ := weight_difference_bound
  have hC : k * paired_integrals_eq_diagonal p n c ≤ paired_integrals_eq_diagonal p n (aggregate_projective_profiles N (fun _ => a) fun _ => c) := by
    refine projective_gap_of_pointwise_gap N hW ha hc (fun i μ _ => hint i μ) hk fun m μ _ => ?_
    by_cases h0 : (a m μ : ℝ) - c m μ = 0
    · left; exact_mod_cast (sub_eq_zero.1 h0)
    · right; exact (weight_difference_bound m μ h0).2
  have hP : k * projective_profile_pairing p n a c - 2 * n * hi ^ 2 ≤
      ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (projective_family_weight N ((fun _ => a) - fun _ => c) m))
        (com_125.mat_100 p fun μ => min hi.toNNReal μ.toNNReal) := by
    have h1 : ∀ m ∈ Finset.range n, k * (∫ μ in ima_100 p, ((a m μ : ℝ) - c m μ)) - 2 * hi ^ 2 ≤
        pri_101 p (com_125.mat_100 p (projective_family_weight N ((fun _ => a) - fun _ => c) m)) (com_125.mat_100 p fun μ => min hi.toNNReal μ.toNNReal) :=
      fun m _ => profile_comparison_of_bounded_support N hW ha hc m (hca m) hk hlo hlh (hd m)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    simp only [projective_profile_pairing]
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
      fun m _ => difference_support_and_gap N hW m (hca m) hk (hd m) (fun μ => weight_le none m μ)
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h3 : (n : ℝ) * (k * pair_indexed_matrix * Real.log p) ≤ k * pair_indexed_matrix * T := by
      have : 0 ≤ k * pair_indexed_matrix := by positivity
      nlinarith
    simp only [projective_weight_sum_1]
    linarith
  have hG' : 3 * hi * projective_weight_sum_1 p n N (fun _ => a) (fun _ => c) / (k - 2) ≤ 9 * pair_indexed_matrix ^ 2 * T := by
    have valuation_condition_of_analytic_hypotheses : 0 < k - 2 := by linarith
    rw [div_le_iff₀ valuation_condition_of_analytic_hypotheses]
    have h1 : 3 * hi * projective_weight_sum_1 p n N (fun _ => a) (fun _ => c) ≤ 3 * hi * (k * pair_indexed_matrix * T) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    have h2 : hi * pair_indexed_matrix ≤ pair_indexed_matrix ^ 2 := by nlinarith
    have adj_101 : 0 ≤ T := by linarith
    have h3 : 3 * hi * (k * pair_indexed_matrix * T) ≤ 9 * pair_indexed_matrix ^ 2 * T * (k - 2) := by
      have : 3 * hi * (k * pair_indexed_matrix * T) = 3 * k * T * (hi * pair_indexed_matrix) := by ring
      rw [this]
      have h4 : 3 * k * T * (hi * pair_indexed_matrix) ≤ 3 * k * T * pair_indexed_matrix ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 : 3 * k * T * pair_indexed_matrix ^ 2 ≤ 9 * pair_indexed_matrix ^ 2 * T * (k - 2) := by
        have : 0 ≤ pair_indexed_matrix ^ 2 * T := by positivity
        nlinarith
      linarith
    linarith
  have hsplit : prime_family_estimate_2 p n (fun b' : σ₁ => b (some (.inr b'))) =
      paired_integrals_eq_diagonal p n c + ∑ b' ∈ Finset.univ.filter (· ≠ j), paired_integrals_eq_diagonal p n (b (some (.inr b'))) := by
    rw [Finset.filter_ne', prime_family_estimate_2, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [hsplit]
  have h_le_3117 : 4 * n * hi ^ 2 + 18 * pair_indexed_matrix ^ 2 * T ≤ 100 * pair_indexed_matrix ^ 2 * T ^ 2 := by
    have h1 : hi ^ 2 ≤ pair_indexed_matrix ^ 2 := by nlinarith
    have h2 : (n : ℝ) * hi ^ 2 ≤ 2 * T * pair_indexed_matrix ^ 2 := by nlinarith
    have h3 : T ≤ T ^ 2 := by nlinarith
    have h4 : pair_indexed_matrix ^ 2 * T ≤ pair_indexed_matrix ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith
  have mem_of_coeff_mem : hi * (k * paired_integrals_eq_diagonal p n c) ≤ hi * paired_integrals_eq_diagonal p n (aggregate_projective_profiles N (fun _ => a) fun _ => c) :=
    mul_le_mul_of_nonneg_left hC hlt_200.le
  nlinarith

end com_125.ResidueIntegration_4
