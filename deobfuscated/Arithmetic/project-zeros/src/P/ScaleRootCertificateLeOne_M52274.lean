module
public import P.MeasurableConcatenateIntervals_M64885

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeMeasure_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1 ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

private theorem scale_root_certificate_le_one (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k ≤ 1 := by
  unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  · exact le_rfl
  · exact zero_le_one
  · exact zero_le_one

private theorem mem_log_window {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) :
    h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) * η) < μ ∧
      μ ≤ h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1) * η) := by
  obtain ⟨t, ht⟩ : ∃ t, t = Real.log (μ / h) / η := ⟨_, rfl⟩
  rw [← ht]
  have hc : (((⌈t⌉ - 1 : ℤ)) : ℝ) = (⌈t⌉ : ℝ) - 1 := by push_cast; ring
  have hlt : (⌈t⌉ : ℝ) - 1 < t := by linarith [Int.ceil_lt_add_one t]
  have hle : t ≤ (⌈t⌉ : ℝ) := Int.le_ceil t
  have hpos : 0 < μ / h := div_pos hμ hh
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (t * η) = μ / h := by
    rw [ht, div_mul_cancel₀ _ hη.ne', Real.exp_log hpos]
  rw [hc]
  constructor
  · have h1 : Real.exp (((⌈t⌉ : ℝ) - 1) * η) < Real.exp (t * η) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt hη)
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, lt_div_iff₀ hh] at h1
    linarith
  · have h1 : Real.exp (t * η) ≤ Real.exp (((⌈t⌉ : ℝ) - 1 + 1) * η) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hη.le)
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, div_le_iff₀ hh] at h1
    linarith

private theorem weight_ceil_pred_eq_zero {h η μ : ℝ} {ω : RootEnumerationCertificate} (hoff : ∀ j k, ¬ matrix_family_prime_weight_condition.admissible_scale_index η k → ω j k = 0)
    (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) (hout : ¬ (6 / 5 * h < μ ∧ μ ≤ 8 / 5 * h)) (j : ℕ) :
    ω j (⌈Real.log (μ / h) / η⌉ - 1) = 0 := by
  apply hoff
  rintro ⟨h1, h2⟩
  obtain ⟨t1, t2⟩ := mem_log_window hh hη hμ
  apply hout
  have a1 := mul_le_mul_of_nonneg_left h1 hh.le
  have a2 := mul_le_mul_of_nonneg_left h2 hh.le
  constructor <;> linarith

private theorem measure_error_bound_zero {h β : ℝ} {r : ℕ} (l : ℕ) {m : ℝ} (hm : 0 < m) : measure_error_bound h β r 0 0 l m = 0 := by
  unfold measure_error_bound
  have hz : max 0 (6 * min (scale_by_seven_fifths h * 0) m - 3 * scale_by_seven_fifths h * 0 - 2 * m) = (0 : ℝ) := by
    rw [mul_zero, min_eq_left hm.le]
    apply max_eq_left
    linarith
  rw [hz]
  simp

theorem scale_certificate_comparison {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {Φ : Type} {h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate}
    (hN : FiniteScaleParameters h η β r k₀) (hle : ∀ α j k, h_loc_23096 α j k ≤ matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ α.2 j k)
    (hoff : ∀ α j k, ¬ matrix_family_prime_weight_condition.admissible_scale_index η k → h_loc_23096 α j k = 0) (α : Φ × Fin (r + 1)) (l : Fin (coordinates_of_weight_operator β r + 1))
    (j : ℕ) (μ : ℝ) :
    |((((3 : ℕ) : ℝ≥0) * Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r))⁻¹ : ℝ≥0) *
        (sign_order_data_of_two_families (coordinates_of_weight_operator β r) (scale_by_seven_fifths h) ((h_loc_23096 α).concatenate_intervals h η) (RootEnumerationCertificate.concatenate_intervals (fun j k => (r : ℝ≥0) * h_loc_23096 α j k) h η) l j μ : ℝ) -
      ((root_certificate_at_admissible_scale (β := β) h η h_loc_23096 (α, l)).concatenate_intervals h η j μ : ℝ)| ≤ 10 * η := by
  have hh := hN.h_pos
  have hη := hN.inv_sq_pos
  have ha : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; positivity
  have hρ : (0 : ℝ) ≤ (scale_threshold β r : ℝ) := Nat.cast_nonneg _
  have h_loc_16179 : (((((3 : ℕ) : ℝ≥0) * Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r))⁻¹ : ℝ≥0) : ℝ) =
      (3 * scale_by_seven_fifths h * scale_threshold β r)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg ha.le hρ)]
    push_cast
    ring
  rw [h_loc_16179, inv_mul_eq_div]
  by_cases combine_arithmetic_bounds : μ ∈ real_parameter_region (scale_by_seven_fifths h) ∧ μ ≤ 3 * scale_by_seven_fifths h
  · exact concatenated_interval_estimate hN (fun j k => (hle α j k).trans (scale_root_certificate_le_one r η k₀ α.2 j k)) l j combine_arithmetic_bounds.1 combine_arithmetic_bounds.2
  have h_le_6864 : (0.76 : ℝ) = 19 / 25 := by norm_num
  have hout : ¬ (6 / 5 * h < μ ∧ μ ≤ 8 / 5 * h) := by
    rintro ⟨h1, h2⟩
    apply combine_arithmetic_bounds
    refine ⟨?_, ?_⟩
    · show (0.76 : ℝ) * scale_by_seven_fifths h ≤ μ
      rw [h_le_6864, scale_by_seven_fifths]
      linarith
    · rw [scale_by_seven_fifths]
      linarith
  have hK : ((root_certificate_at_admissible_scale (β := β) h η h_loc_23096 (α, l)).concatenate_intervals h η j μ : ℝ) = 0 := by
    show ((combine_root_certificates_1 h η β r (h_loc_23096 α) (fun j k => (r : ℝ≥0) * h_loc_23096 α j k) l).concatenate_intervals h η j μ : ℝ) = 0
    unfold RootEnumerationCertificate.concatenate_intervals
    split_ifs with hμ
    · have h0 := weight_ceil_pred_eq_zero (hoff α) hh hη hμ hout j
      have hm : 0 < is_term_mul h η (⌈Real.log (μ / h) / η⌉ - 1) := by unfold is_term_mul; positivity
      simp only [combine_root_certificates_1, h0, mul_zero, NNReal.coe_zero]
      rw [measure_error_bound_zero _ hm]
      simp
    · simp
  have hT : (sign_order_data_of_two_families (coordinates_of_weight_operator β r) (scale_by_seven_fifths h) ((h_loc_23096 α).concatenate_intervals h η) (RootEnumerationCertificate.concatenate_intervals (fun j k => (r : ℝ≥0) * h_loc_23096 α j k) h η) l j μ : ℝ)
      = 0 := by
    by_cases hs : μ ∈ real_parameter_region (scale_by_seven_fifths h)
    · have h_lt_560 : 3 * scale_by_seven_fifths h < μ := by
        by_contra hc
        exact combine_arithmetic_bounds ⟨hs, not_lt.mp hc⟩
      have hμ : 0 < μ := by linarith
      have h0 : (h_loc_23096 α).concatenate_intervals h η j μ = 0 := by
        unfold RootEnumerationCertificate.concatenate_intervals
        rw [if_pos hμ]
        exact weight_ceil_pred_eq_zero (hoff α) hh hη hμ hout j
      have h_loc_23187 : RootEnumerationCertificate.concatenate_intervals (fun j k => (r : ℝ≥0) * h_loc_23096 α j k) h η j μ = 0 := by
        unfold RootEnumerationCertificate.concatenate_intervals
        rw [if_pos hμ]
        simp only [weight_ceil_pred_eq_zero (hoff α) hh hη hμ hout j, mul_zero]
      have hg : prime_weight_term (scale_by_seven_fifths h) ((h_loc_23096 α).concatenate_intervals h η) j μ = 0 := by
        unfold prime_weight_term
        rw [h0, NNReal.coe_zero, mul_zero, min_eq_left hμ.le]
        apply max_eq_left
        linarith
      simp only [sign_order_data_of_two_families, Set.indicator_of_mem hs]
      rw [NNReal.coe_eq_zero, Real.toNNReal_eq_zero, hg, h0, h_loc_23187]
      simp
    · simp [sign_order_data_of_two_families, Set.indicator, hs]
  rw [hT, hK, zero_div, sub_zero, abs_zero]
  linarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeMeasure_4
