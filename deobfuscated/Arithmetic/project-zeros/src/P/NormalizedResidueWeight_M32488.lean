module
public import P.InvMemAndExistsLift_M98280
public import P.InvariantPairEstimate_M07945
public import P.NonnegativeBoundProfile_M19487

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeMeasure_4

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds

theorem normalized_residue_weight {h η β : ℝ} {r : ℕ} {Φ : Type} (hr : 1 ≤ r) (h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate)
    (α : Φ × Fin (r + 1)) :
    (Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) * (scale_threshold β r : ℝ≥0)⁻¹) •
        complex_period_condition.sign_order_of_weights (2 * r : ℝ≥0) (ResidueMeasure_9.inv_mem_and_exists_lift h η β r h_loc_23096) α =
      Real.toNNReal (scale_by_seven_fifths h) • sign_order_of_bounds (coordinates_of_weight_operator β r) ((h_loc_23096 α).concatenate_intervals h η) (RootEnumerationCertificate.concatenate_intervals (fun j k => (r : ℝ≥0) * h_loc_23096 α j k) h η) := by
  have hρ : (scale_threshold β r : ℝ≥0) ≠ 0 := by
    have : 1 ≤ scale_threshold β r := by unfold scale_threshold; omega
    exact_mod_cast (show scale_threshold β r ≠ 0 by omega)
  have hc : Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) * (scale_threshold β r : ℝ≥0)⁻¹ = Real.toNNReal (scale_by_seven_fifths h) := by
    rw [mul_comm (scale_by_seven_fifths h), Real.toNNReal_mul (by positivity), Real.toNNReal_natCast, mul_comm, ← mul_assoc,
      inv_mul_cancel₀ hρ, one_mul]
  rw [hc]
  congr 1
  funext l j μ
  have hr0 : (0 : ℝ≥0) < r := by exact_mod_cast hr
  have hpos : (((coordinates_of_weight_operator β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  have hle : (l : ℕ) ≤ coordinates_of_weight_operator β r := Nat.lt_succ_iff.mp l.isLt
  simp only [complex_period_condition.sign_order_of_weights, ResidueMeasure_9.inv_mem_and_exists_lift, ResidueMeasure_9.coordinate_ratio_weight, RootEnumerationCertificate.concatenate_intervals, DiscreteScaleBounds.sign_order_of_bounds, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [show ((coordinates_of_weight_operator β r - (l : ℕ) + r : ℕ) : ℝ≥0) = ((coordinates_of_weight_operator β r - (l : ℕ) : ℕ) : ℝ≥0) + r by push_cast; ring]
    field_simp
  · simp

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeMeasure_4
