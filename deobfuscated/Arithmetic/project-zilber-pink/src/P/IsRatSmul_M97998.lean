module
public import P.ExistsFiltrationApproximation_M82896
public import P.FieldRangeLeOfRatiosGenerate_M75980
public import P.ResidueWeightEqSucc_M71103
public import P.DiscreteScaleBounds_M56445

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem IsRat.is_rat_smul {w : FlatUltrafilterModel L} {y : w.W.M.F} {R B : ℝ} (hy : w.IsRat y R B) (ξ : ℝ≥0) :
    w.IsRat (ξ • y) (ξ * R) (ξ * B) := by
  exact hy.smul ξ

theorem bounded_integral_filtration_2 {w : FlatUltrafilterModel L} {z : w.W.M.F} {R' : ℝ} (h : scale_radius_condition z 1 R') : weighted_atlas_transform.is_bounded_integral_filtration z ⌈R'⌉₊ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have := h.1 a
    simpa using this
  · apply top_unique
    rw [← h.2.1]
    exact z.anti (by have := Nat.le_ceil R'; linarith)
  · apply h.2.2
    have := Nat.le_ceil R'
    push_cast
    linarith

theorem exists_scaled_rational_approximation (w : FlatUltrafilterModel L) {y : w.W.M.F} {R B : ℝ} (hy : w.IsRat y R B) {l : ℝ} (hl : 1 ≤ l) :
    ∃ (z : w.W.M.F) (N : ℕ), w.type_a_weight_parity_condition z ∧ weighted_atlas_transform.is_bounded_integral_filtration z N ∧ (N : ℝ) ≤ l * R + 3 ∧ |z.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 ∧
      w.height_1 z ≤ l * B ∧ dist z (l.toNNReal • y) ≤ 2 := by
  have hlo_200 : (0 : ℝ) ≤ l := by linarith
  have hlo_118 : 0 ≤ R := by
    by_contra hneg
    push_neg at hneg
    have h1 := hy.range.1
    have h2 := hy.range.2 (-R) (by linarith)
    rw [h1] at h2
    have h3 := congrArg (Fin_101.eta_100 (M := w.W.M)) h2
    rw [Fin_101.bottom_weight_eq_zero, Fin_101.rank_top_eq_card, w.W.mass] at h3
    simp at h3
  have hy' := IsRat.is_rat_smul hy l.toNNReal
  rw [Real.coe_toNNReal _ hlo_200] at hy'
  obtain ⟨z, hf, hm, hD, hd, h_loc_21451, -⟩ := exists_filtration_approximation w hy' one_pos (le_refl (l * R + 2 * 1))
  refine ⟨z, ⌈l * R + 2 * 1⌉₊, hf, bounded_integral_filtration_2 hm, ?_, by linarith, hD, by linarith⟩
  have hR : 0 ≤ l * R := mul_nonneg hlo_200 hlo_118
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ l * R + 2 * 1)
  linarith

end com_125.Field.Quantitative_1
