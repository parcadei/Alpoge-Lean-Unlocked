module

public import P.CoordinatesOfWeightOperator_M75473
public import P.ExistsChartForParameterFiber_M97304

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteTypeMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {w : com_125.FlatUltrafilterModel} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem place_parameter_estimate {S S₁ δ : ℝ} (hr : SeparatedScaleBounds S S₁ δ) (v : marked_geometric_fiber) {q : ℕ} [NeZero q] (q' : ℕ) [NeZero q']
    {Y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => q)} {R D o σ : ℝ} (hr1 : 1 ≤ r) (hσ : 1 ≤ σ) (h_loc_6297 : σ ≤ S₁)
    (hH : Real.log (∏ _α : AdmissibleScale Φ β r, (q : ℝ)) ≤ σ ^ 2) (h_mem_1920 : (scale_threshold β r : ℝ) ≤ S₁) (hRS : R ≤ S₁)
    (hR : (scale_threshold β r : ℝ) * R + 20 * ((scale_threshold β r : ℝ) + 1) * σ * (1 + Real.log (σ / δ)) + (scale_threshold β r : ℝ) + 3 ≤ S₁)
    (hD : (scale_threshold β r : ℝ) * D + ((scale_threshold β r : ℝ) + 3) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : cartier_image_condition Y R D o) :
    cartier_image_condition (change_box_modulus (β := β) v q' Y) (R + 40 * σ * (1 + Real.log (σ / δ)) + 4) (D + 3 * S₁ ^ 6 * Real.log S)
      (o + 6 * δ) := by
  have hδ1 : δ ≤ 1 := hr.inv_le_one_1
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (by have := hr.power_lower_bound; positivity) hr.inv_scale_le
  have hS0 : (0 : ℝ) ≤ S / 10 ^ 9 := by have := hr.bound_refl; positivity
  have h_le_6265 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.bound_refl])
  have hK : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h_loc_19426 : (scale_threshold β r : ℝ) = (coordinates_of_weight_operator β r : ℝ) + 2 * r := by simp [scale_threshold]
  have h_le_6257 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have h_ne_zero_529 : (0 : ℝ) ≤ coordinates_of_weight_operator β r := Nat.cast_nonneg _
  rw [h_loc_19426] at h_mem_1920 hR hD
  have h_lt_505 : (0 : ℝ) < (coordinates_of_weight_operator β r : ℝ) + 2 * r := by linarith
  have hL : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ prime_bound_le]; linarith)
  have hX : 0 ≤ σ * (1 + Real.log (σ / δ)) := by positivity
  have h_le_8202 : 0 ≤ (r : ℝ) * (S₁ ^ 6 * Real.log S) := mul_nonneg (by linarith) hK
  have h1 := cartier_image_smul hr (scale_threshold β r : ℝ≥0) (by simpa [h_loc_19426] using h_mem_1920) hRS (by
      rcases le_or_gt 0 D with hD0 | hD0
      · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 2 * r - 1) hD0,
          mul_nonneg (by linarith : (0 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 2 * r + 3) hK]
      · linarith) h
  simp only [NNReal.coe_natCast] at h1
  rw [h_loc_19426] at h1
  have h2 := ExtendedRiemannHypothesis_1.complex_period_condition.finite_weight_family_estimate (q' := fun _ : AdmissibleScale Φ β r => q') hr v (2 * r : ℝ≥0)
    (by push_cast; linarith) hσ h_loc_6297 hH (by push_cast; nlinarith) (by push_cast; nlinarith) h1
  push_cast at h2
  have h3 := cartier_image_smul hr ((scale_threshold β r : ℝ≥0)⁻¹) (by
      simp only [NNReal.coe_inv, NNReal.coe_natCast]
      rw [h_loc_19426]
      have := inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 2 * r by linarith)
      linarith [hr.power_lower_bound]) (by nlinarith) (by nlinarith) h2
  simp only [NNReal.coe_inv, NNReal.coe_natCast] at h3
  rw [h_loc_19426] at h3
  refine cartier_image_condition_mono h3 ?_ ?_ ?_
  · have key : ((coordinates_of_weight_operator β r : ℝ) + 2 * r) * R + δ + 20 * ((coordinates_of_weight_operator β r : ℝ) + 2 * r + 1) * σ * (1 + Real.log (σ / δ)) +
        (coordinates_of_weight_operator β r : ℝ) + 2 ≤ ((coordinates_of_weight_operator β r : ℝ) + 2 * r) * (R + 40 * σ * (1 + Real.log (σ / δ)) + 4 - δ) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) + 2 * r - 1) hX,
        mul_le_mul_of_nonneg_right hδ1 h_lt_505.le]
    have := (inv_mul_le_iff₀ h_lt_505).2 key
    nlinarith
  · have key : ((coordinates_of_weight_operator β r : ℝ) + 2 * r) * D + S₁ ^ 6 * Real.log S + ((coordinates_of_weight_operator β r : ℝ) + 2) * (S₁ ^ 6 * Real.log S) ≤
        ((coordinates_of_weight_operator β r : ℝ) + 2 * r) * (D + 2 * (S₁ ^ 6 * Real.log S)) := by
      nlinarith [mul_nonneg h_ne_zero_529 hK]
    have := (inv_mul_le_iff₀ h_lt_505).2 key
    nlinarith
  · have key : ((coordinates_of_weight_operator β r : ℝ) + 2 * r) * o + δ + (2 * ((coordinates_of_weight_operator β r : ℝ) + 2 * r) + (coordinates_of_weight_operator β r : ℝ) + 3) * δ ≤
        ((coordinates_of_weight_operator β r : ℝ) + 2 * r) * (o + 5 * δ) := by
      nlinarith [mul_le_mul_of_nonneg_right hδ1 h_lt_505.le, mul_nonneg h_ne_zero_529 prime_bound_le.le]
    have := (inv_mul_le_iff₀ h_lt_505).2 key
    nlinarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteTypeMeasure
