module
public import P.DistLeOfRareResidueError_M33057
public import P.SmulStepBounds_M76334
import P.ExistsUniformWeightPowerBound_M00188
import P.IndependentSumMatrixEstimate_M99878
import P.ExistsThresholdForLogBound_M45441

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_filtration_approximation (w : FlatUltrafilterModel L) {y : w.W.M.F} {R B : ℝ} (h : w.IsRat y R B) {δ R' : ℝ}
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ u, w.type_a_weight_parity_condition u ∧ scale_radius_condition u δ R' ∧ w.height_1 u ≤ B ∧ dist u y ≤ 2 * δ ∧ |u.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * δ ∧
      filtration_comparison (2 * δ) u y := by
  have hm : paired_integrals_eq_diagonal (w.W.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact w.W.mass
  obtain ⟨θ, ⟨h_ne_zero_1249, h_le_7163⟩, hD⟩ := w.exists_agreeing_functional h.fin hδ
  have exists_square_parameter_configuration : ∀ a, ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := by
    intro a
    rw [Mri_100.shift_step, Mri_100.rounded_filtration_step]
    have e : a - -θ - θ = a := by ring
    rw [e]
  have hlo : ∀ a, a ≤ θ + δ * ⌈a / δ⌉ := by
    intro a
    have h1 := Int.le_ceil (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  have hhi : ∀ a, θ + δ * ⌈a / δ⌉ < a + 2 * δ := by
    intro a
    have h1 := Int.ceil_lt_add_one (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  obtain ⟨h_loc_14115, h_loc_17712⟩ := h.fin
  obtain ⟨hyT, h_mem_824⟩ := h.range
  have hdist : dist ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)) y ≤ 2 * δ := by
    have hr := Mri_100.dist_discretization_le (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at hr
    calc dist ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)) y
        ≤ dist ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)) (y.modular_transition δ θ hδ) + dist (y.modular_transition δ θ hδ) y :=
          dist_triangle _ _ _
      _ = |-θ| + dist y (y.modular_transition δ θ hδ) := by
          rw [Mri_100.dist_scalar_action hm, dist_comm (y.modular_transition δ θ hδ) y]
      _ ≤ δ + δ := by
          rw [abs_neg, abs_of_nonneg h_ne_zero_1249]
          exact add_le_add h_le_7163.le hr
      _ = 2 * δ := by ring
  refine ⟨(y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ), ⟨h_loc_14115.subset ?_, fun a => ?_⟩, ⟨fun a => ?_, ?_, ?_⟩, ?_, hdist, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, (exists_square_parameter_configuration a).symm⟩
  · rw [exists_square_parameter_configuration a]
    exact h_loc_17712 _
  · rw [exists_square_parameter_configuration a, exists_square_parameter_configuration (δ * ⌈a / δ⌉)]
    have e : δ * (⌈a / δ⌉ : ℝ) / δ = ⌈a / δ⌉ := by field_simp
    rw [e, Int.ceil_intCast]
  · rw [exists_square_parameter_configuration]
    apply top_unique
    calc ⊤ = y.step (-R) := hyT.symm
      _ ≤ y.step (θ + δ * ⌈-R' / δ⌉) := y.anti (by linarith [hhi (-R')])
  · intro a ha
    rw [exists_square_parameter_configuration]
    exact h_mem_824 _ (by linarith [hlo a])
  · have e := w.height_smul_translate 1 (-θ) (y.modular_transition δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hD.trans h.ht
  · have hmn := Mri_100.abs_sub_le_dist_of_normalized hm ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)) y
    rw [h.mean, sub_zero] at hmn
    exact hmn.trans hdist
  · intro a
    rw [exists_square_parameter_configuration a]
    exact ⟨y.anti (by linarith [hhi a]), y.anti (by linarith [hlo a])⟩

end com_125.Field.Quantitative_1
