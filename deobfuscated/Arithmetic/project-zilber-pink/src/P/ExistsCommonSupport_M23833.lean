module
public import P.ExistsWeightedFiberApproximation_M92514
public import P.EqZeroOfDerivationRelation_M34779
public import P.ExistsDerivationOverAlgebraicExtension_M42796

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.ScaleStepHypotheses
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

theorem exists_common_support {shi_101 shifted_entries_eq_blocks is_term_of_coordinate_selection pB Φ₁ Φ₂ : w.W.M.F} {R B B₁ δ E root_span_mod UniformBounds_1 : ℝ} (ν : w.LocalDivisorSpaces)
    (hA : w.IsRat shi_101 R B) (hB : w.IsRat shifted_entries_eq_blocks R B) (hme_110 : w.local_divisor_weight ν shi_101 ≤ root_span_mod) (h_loc_2730 : w.local_divisor_weight ν shifted_entries_eq_blocks ≤ UniformBounds_1)
    (h_le_1245 : dist shi_101 is_term_of_coordinate_selection ≤ E) (h_loc_15222 : dist shifted_entries_eq_blocks pB ≤ E) (h_loc_11070 : Φ₁.mul_volume_ball_le_lintegral_of_circle_average = 0) (h_loc_13202 : Φ₂.mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hΦ₁ : w.WeightedFiberEstimate Φ₁ R B₁ δ) (hΦ₂ : w.WeightedFiberEstimate Φ₂ R B₁ δ) (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ y : w.W.M.F, w.IsRat y (22 * R + 56) (2 * B + 2 * B₁ + 100 * w.extension_set_of_finset * R * Real.log (100 * R / δ)) ∧
      dist y ((is_term_of_coordinate_selection ⊞₂ (pB ⊞₂ Φ₁)) ⊞₂ Φ₂) ≤ 2 * E + 30 * δ ∧
      w.local_divisor_weight ν y ≤ root_span_mod + UniformBounds_1 + 2 * B₁ - polynomial_sum_bound ν Φ₁ - polynomial_sum_bound ν Φ₂ + 100 * w.extension_set_of_finset * R * Real.log (100 * R / δ) +
        30 * δ * w.local_divisor_measure ν := by
  obtain ⟨v₁, hv₁, h_loc_11937, h_arg_10413⟩ :=
    exists_weighted_fiber_approximation_1 w (S := R + R + 4) (E := δ + 8 * δ) hB h_loc_11070 hΦ₁ hδ hδ1 hR hR rfl rfl
  have h_loc_13332 : w.WeightedFiberEstimate v₁ (2 * (R + R + 4)) (w.height_1 v₁) 0 :=
    ⟨v₁, ⟨hv₁.fin, hv₁.mean, hv₁.range, le_rfl⟩, by simp⟩
  obtain ⟨v₂, hv₂, h_loc_8934, h_arg_189⟩ :=
    exists_weighted_fiber_approximation_1 w (S := R + 2 * (R + R + 4) + 4) (E := 0 + 8 * δ) hA hv₁.mean h_loc_13332 hδ hδ1 hR
      (by linarith) rfl rfl
  obtain ⟨y, hy, hdy, hlo_117⟩ :=
    exists_weighted_fiber_approximation_1 w (S := 2 * (R + 2 * (R + R + 4) + 4) + R + 4) (E := δ + 8 * δ) hv₂ h_loc_13202 hΦ₂ hδ hδ1
      (by linarith) hR rfl rfl
  have hc : 0 < w.extension_set_of_finset := lt_of_lt_of_le (by exact_mod_cast w.basis_card_pos) w.card_domain_le_bound
  set Λ := Real.log (100 * R / δ) with hΛ
  have h_le_3902 : 0 ≤ Λ := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have exh_100 : ∀ T : ℝ, 0 < T → T ≤ 100 * R → Real.log (T / δ) ≤ Λ := fun T hT hT' =>
    Real.log_le_log (div_pos hT hδ) (by gcongr)
  have h₁ : w.extension_set_of_finset * (R + R + 4) * Real.log (2 * (R + R + 4) / δ) ≤ w.extension_set_of_finset * (R + R + 4) * Λ :=
    mul_le_mul_of_nonneg_left (exh_100 _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have h₂ : w.extension_set_of_finset * (R + 2 * (R + R + 4) + 4) * Real.log (2 * (R + 2 * (R + R + 4) + 4) / δ) ≤
      w.extension_set_of_finset * (R + 2 * (R + R + 4) + 4) * Λ :=
    mul_le_mul_of_nonneg_left (exh_100 _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have h₃ : w.extension_set_of_finset * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) *
        Real.log (2 * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) / δ) ≤
      w.extension_set_of_finset * (2 * (R + 2 * (R + R + 4) + 4) + R + 4) * Λ :=
    mul_le_mul_of_nonneg_left (exh_100 _ (by linarith) (by linarith)) (mul_nonneg hc.le (by linarith))
  have hK : 0 ≤ w.extension_set_of_finset * Λ * (82 * R - 44) := mul_nonneg (mul_nonneg hc.le h_le_3902) (by linarith)
  refine ⟨y, ⟨hy.fin, hy.mean, ?_, ?_⟩, ?_, ?_⟩
  · convert hy.range using 1
    ring
  · linarith [hy.ht, hv₂.ht, hv₁.ht]
  · have e₁ := MetricCone.dist_translate_scaled_sum v₂ Φ₂ (is_term_of_coordinate_selection ⊞₂ (pB ⊞₂ Φ₁)) Φ₂
    have e₂ := dist_triangle v₂ (shi_101 ⊞₂ v₁) (is_term_of_coordinate_selection ⊞₂ (pB ⊞₂ Φ₁))
    have e₃ := MetricCone.dist_translate_scaled_sum shi_101 v₁ is_term_of_coordinate_selection (pB ⊞₂ Φ₁)
    have e₄ := dist_triangle v₁ (shifted_entries_eq_blocks ⊞₂ Φ₁) (pB ⊞₂ Φ₁)
    have e₅ := MetricCone.dist_translate_scaled_sum shifted_entries_eq_blocks Φ₁ pB Φ₁
    have e₆ := dist_triangle y (v₂ ⊞₂ Φ₂) ((is_term_of_coordinate_selection ⊞₂ (pB ⊞₂ Φ₁)) ⊞₂ Φ₂)
    simp only [dist_self, add_zero] at e₁ e₅
    linarith
  · have hT : 0 ≤ δ * w.local_divisor_measure ν := mul_nonneg hδ.le (com_125.Field.Quantitative_1.local_divisor_weight_nonneg ν)
    have hd₁ : w.local_divisor_weight ν v₁ = w.height_1 v₁ - polynomial_sum_bound ν v₁ := rfl
    have k₁ := h_arg_10413 ν
    have k₂ := h_arg_189 ν
    have k₃ := hlo_117 ν
    linarith

end com_125.Field.Quantitative_1.ScaleStepHypotheses
