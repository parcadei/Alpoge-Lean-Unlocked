module
public import P.SmulStepBounds_M76334
public import P.FieldRangeLeOfRatiosGenerate_M75980
public import P.ResidueWeightEqSucc_M71103
public import P.DiscreteScaleBounds_M56445

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A}

theorem IsRat.is_rat_smul {y : A.M.F} {R B : ℝ} (hy : IsRat d y R B) (ξ : ℝ≥0) :
    IsRat d (ξ • y) (ξ * R) (ξ * B) := by
  refine ⟨hy.fin.smul ξ, by rw [Mri_100.residue_weight_eq_succ, hy.mean, mul_zero], hy.range.smul ξ, ?_⟩
  have h := d.density_shift_smul ξ 0 y
  rw [Mri_100.scalar_action_zero] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left hy.ht ξ.2

theorem bounded_integral_filtration_2 {z : A.M.F} {R' : ℝ} (h : scale_radius_condition z 1 R') : weighted_atlas_transform.is_bounded_integral_filtration z ⌈R'⌉₊ := by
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

theorem exists_scaled_rational_approximation (hA : d.UniformBoxBounds 2000) {y : A.M.F} {R B : ℝ} (hy : IsRat d y R B) {l : ℝ}
    (hl : 1 ≤ l) :
    ∃ (z : A.M.F) (N : ℕ), A.type_a_weight_parity_condition z ∧ weighted_atlas_transform.is_bounded_integral_filtration z N ∧ (N : ℝ) ≤ l * R + 3 ∧ |z.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 ∧
      d.D z ≤ l * B ∧ dist z (l.toNNReal • y) ≤ 2 := by
  have hlo_200 : (0 : ℝ) ≤ l := by linarith
  have hy' := com_125.IsRat.is_rat_smul hy l.toNNReal
  rw [Real.coe_toNNReal _ hlo_200] at hy'
  obtain ⟨z, hf, hm, hD, hd, h_loc_21451, -⟩ := exists_filtration_approximation hA hy' one_pos (le_refl (l * R + 2 * 1))
  refine ⟨z, ⌈l * R + 2 * 1⌉₊, hf, bounded_integral_filtration_2 hm, ?_, by linarith, hD, by linarith⟩
  have hR : 0 ≤ l * R := mul_nonneg hlo_200 (Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep.IsRat.radius_nonneg_of_is_rat hy)
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ l * R + 2 * 1)
  linarith

end com_125
