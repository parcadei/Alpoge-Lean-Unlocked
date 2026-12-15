module
public import P.UltrascaleModularBounds_M00699
public import P.EventuallyScaleStepBound_M67811
public import P.AdjointInvariantProjector_M93831
public import P.FiniteBallEstimate_M71805
public import P.NonzeroOfAvoidsSubgroup_M96627
public import P.ValuationComparisonOfLinearForms_M80650
public import P.ExistsRightInverseMinorBound_M43255

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem exists_scale_step_parameters : ∀ c' : ℕ, ∃ h_arg_3977 C₀ : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ, ∀ {B x h_arg_11094 Θ : ℝ} {sc : RationalUltrascale} {h η : ℝ}
    {M : ℕ} {z : ℝ} (hh : 0 < h) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50), 1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η M →
    100 ≤ z → z ≤ h_arg_11094 → sc.n * Real.log sc.Y ≤ z → ExtendedRiemannHypothesis_1.AdjointInvariantProjector c' sc (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (matrix_sequence_bound_1.integer_scale η)) Θ z :=
  FiniteMeasureSum_4.nonzero_of_avoids_subgroup

theorem finite_root_family_estimate : ∀ c' : ℕ, ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ, ∀ {B x h_arg_11094 Θ : ℝ} {sc : RationalUltrascale} {h η : ℝ}
    {M : ℕ} {z : ℝ} {σ : Type} [Fintype σ] {P : σ → RootEnumerationCertificate} {m N : ℕ} {e : σ → ℕ}
    (hh : 0 < h) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50), 1 ≤ x → ScaleStepHypotheses ce c c' B x h_arg_11094 Θ sc h η M → m ≤ sc.n →
    (∀ α, (P α).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) → (Fintype.card σ : ℝ) ≤ Θ →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    Θ ^ 20 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) →
    ∃ Ω : σ → ℕ, ExtendedRiemannHypothesis_1.Frame c' sc (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (matrix_sequence_bound_1.integer_scale η)) Θ z N (root_window_weight h η P) (fun α => 2 ^ e α) Ω :=
  FiniteMeasureSum_4.valuation_comparison_of_linear_forms

theorem scale_step_root_estimate (hH : galois_field_measure_condition) : ∀ c' : ℕ, ∃ h_arg_3977 C₀ : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ, ∀ {B x h_arg_11094 Θ : ℝ}
    {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {M : ℕ} {z : ℝ} {σ : Type} {P : σ → RootEnumerationCertificate} {m : ℕ} {e : σ → ℕ},
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η M → m ≤ sc.n → (∀ α, (P α).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) → z ≤ h_arg_11094 →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    (∀ α, ((2 ^ e α : ℕ) : ℝ) * (h * sc.T) ^ c' ≤ ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ)) ∧
      (∀ α, Real.log ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ) + z ≤ sc.T / 2) ∧
      ∀ α (Q : ℕ) [NeZero Q], 2 ^ (e α + 2 * sc.n) ≤ Q → Q ≤ 2 ^ (e α + 2 * sc.n) * 2 ^ e α →
        Nonempty (w.InvariantPairApproximation sc Q (root_window_weight h η P α)) :=
  FiniteMeasureSum_4.exi_138 hH

theorem weight_concatenate_intervals {h η : ℝ} {P : RootEnumerationCertificate} {m n : ℕ} (hh : 0 < h) (hη : 0 < η) (hm : m ≤ n)
    (hP : P.AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) : ExtendedRiemannHypothesis_1.family_mass n (P.concatenate_intervals h η) = h * P.wt η m 0 (matrix_sequence_bound_1.integer_scale η) := by
  classical
  obtain ⟨-, -, house_zero_2, hsupp⟩ := hP
  have h_loc_18428 : ∀ μ : ℝ, 0 < μ → ∀ k : ℤ,
      μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) ↔ ⌈Real.log (μ / h) / η⌉ - 1 = k := by
    intro μ hμ k
    have h_loc_12434 : 0 < μ / h := div_pos hμ hh
    rw [Set.mem_Ioc, sub_eq_iff_eq_add, Int.ceil_eq_iff]
    have e1 : h * Real.exp (k * η) < μ ↔ (k : ℝ) < Real.log (μ / h) / η := by
      rw [lt_div_iff₀ hη, Real.lt_log_iff_exp_lt h_loc_12434, lt_div_iff₀ hh, mul_comm h]
    have e2 : μ ≤ h * Real.exp ((k + 1) * η) ↔ Real.log (μ / h) / η ≤ (k : ℝ) + 1 := by
      rw [div_le_iff₀ hη, Real.log_le_iff_le_exp h_loc_12434, div_le_iff₀ hh, mul_comm h]
    rw [e1, e2]
    push_cast
    constructor
    · rintro ⟨a, b⟩; exact ⟨by linarith, b⟩
    · rintro ⟨a, b⟩; exact ⟨by linarith, b⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ j, Set.EqOn (fun μ => ((P.concatenate_intervals h η j μ : ℝ≥0) : ℝ))
      (fun μ => ∑ k ∈ Finset.Ico 0 (matrix_sequence_bound_1.integer_scale η),
        (Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))).indicator (fun _ => (P j k : ℝ)) μ)
      (Set.Ioi 0) := by
    intro j μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    simp only [Set.indicator_apply, h_loc_18428 μ hμ']
    rw [Finset.sum_ite_eq]
    simp only [RootEnumerationCertificate.concatenate_intervals, if_pos hμ']
    split_ifs with hk
    · rfl
    · have h0 : P j (⌈Real.log (μ / h) / η⌉ - 1) = 0 := by
        by_contra eva_108
        exact hk (Finset.mem_Ico.mpr (hsupp j _ eva_108))
      simp [h0]
  have h_loc_10909 : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), ((P.concatenate_intervals h η j μ : ℝ≥0) : ℝ) =
      h * ∑ k ∈ Finset.Ico 0 (matrix_sequence_bound_1.integer_scale η), (P j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioi (exists_ad_nilpotent_eigenvector_of_row_pairings j), integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) ⊆ Set.Ioi 0 :=
        fun x hx => lt_trans (mul_pos hh (Real.exp_pos _)) hx.1
      have hle : h * Real.exp (k * η) ≤ h * Real.exp ((k + 1) * η) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hh.le
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub, setIntegral_const,
        Real.volume_real_Ioc, max_eq_left (by linarith), smul_eq_mul]
      ring
    · intro k _
      exact ((integrableOn_const (μ := MeasureTheory.volume) measure_Ioc_lt_top.ne).integrable_indicator
        measurableSet_Ioc).integrableOn
  unfold ExtendedRiemannHypothesis_1.family_mass RootEnumerationCertificate.wt
  simp_rw [h_loc_10909]
  rw [Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ hm]
  rw [Finset.sum_eq_zero (s := Finset.Ico m n) (fun j hj => ?_), add_zero]
  have h_le_2117 : m ≤ j := (Finset.mem_Ico.mp hj).1
  have hz : ∀ k, P j k = 0 := fun k => house_zero_2 j k h_le_2117
  simp [hz]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1
