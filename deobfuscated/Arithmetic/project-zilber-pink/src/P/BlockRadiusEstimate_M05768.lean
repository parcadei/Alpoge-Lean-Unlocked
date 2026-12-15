module
public import P.ExistsWeightedFiberApproximation_M11466
import P.EqZeroOfDerivationRelation_M91936

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (w : FlatUltrafilterModel)

theorem block_radius_estimate {shi_101 shifted_entries_eq_blocks is_term_of_coordinate_selection pB Φ yh : w.A.M.F} {R₁ mem_top_of_mem_bot transpose_pair_matrix_mul_self B₁ δ E E' root_span_mod UniformBounds_1 : ℝ}
    (ν : DenseRationalPlaceSystem.LocalDivisorSpaces w.A) (hA : IsRat w.d shi_101 R₁ mem_top_of_mem_bot) (hB : IsRat w.d shifted_entries_eq_blocks R₁ transpose_pair_matrix_mul_self) (hR : 1 ≤ R₁)
    (hme_110 : w.d.local_divisor_weight ν shi_101 ≤ root_span_mod) (h_loc_2730 : w.d.local_divisor_weight ν shifted_entries_eq_blocks ≤ UniformBounds_1) (h_le_1245 : dist shi_101 is_term_of_coordinate_selection ≤ E) (h_loc_15222 : dist shifted_entries_eq_blocks pB ≤ E)
    (h_loc_3015 : Φ.mul_volume_ball_le_lintegral_of_circle_average = 0) (hΦ : w.WeightedFiberEstimate Φ R₁ B₁ δ) (hd : dist ((is_term_of_coordinate_selection ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)) yh ≤ E')
    (hy0 : yh.mul_volume_ball_le_lintegral_of_circle_average = 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ root_span_mod + UniformBounds_1 + 2 * B₁ - 2 * polynomial_sum_bound ν Φ + polynomial_sum_bound ν yh + 10 ^ 6 * R₁ * Real.log (100 * R₁ / δ) +
      (2 * E + E' + 60 * δ) * local_divisor_measure ν := by
  have ht := local_divisor_weight_nonneg ν
  obtain ⟨v₁, hv₁, h_loc_11937, h_arg_10413⟩ := exists_weighted_fiber_approximation_1 w hA h_loc_3015 hΦ hδ hδ1 hR hR rfl rfl
  obtain ⟨v₂, hv₂, h_loc_8934, h_arg_189⟩ := exists_weighted_fiber_approximation_1 w hB h_loc_3015 hΦ hδ hδ1 hR hR rfl rfl
  have h_loc_17409 : w.WeightedFiberEstimate v₂ (2 * (R₁ + R₁ + 4)) (w.d.D v₂) 0 :=
    ⟨v₂, ⟨hv₂.fin, hv₂.mean, hv₂.range, le_rfl⟩, (dist_self v₂).le⟩
  have hS₁ : (1 : ℝ) ≤ 2 * (R₁ + R₁ + 4) := by linarith
  obtain ⟨v₃, valuation_third_le_one, h_arg_2715, h_arg_9420⟩ := exists_weighted_fiber_approximation_1 w hv₁ hv₂.mean h_loc_17409 hδ hδ1 hS₁ hS₁ rfl rfl
  have h₁ := h_arg_10413 ν
  have h₂ := h_arg_189 ν
  have h₃ := h_arg_9420 ν
  rw [height_defect_eq_sub w.d ν v₃] at h₃
  rw [height_defect_eq_sub w.d ν v₂] at h₂
  have h_le_429 : 0 ≤ w.d.D v₃ := w.d.degree_nonneg_of_rank_zero valuation_third_le_one.fin
  have hd₁ : dist v₁ (is_term_of_coordinate_selection ⊞₂ Φ) ≤ δ + 8 * δ + E := by
    have := MetricCone.dist_translate_scaled_sum shi_101 Φ is_term_of_coordinate_selection Φ
    rw [dist_self, add_zero] at this
    linarith [dist_triangle v₁ (shi_101 ⊞₂ Φ) (is_term_of_coordinate_selection ⊞₂ Φ)]
  have hd₂ : dist v₂ (pB ⊞₂ Φ) ≤ δ + 8 * δ + E := by
    have := MetricCone.dist_translate_scaled_sum shifted_entries_eq_blocks Φ pB Φ
    rw [dist_self, add_zero] at this
    linarith [dist_triangle v₂ (shifted_entries_eq_blocks ⊞₂ Φ) (pB ⊞₂ Φ)]
  have hd₃ : dist v₃ yh ≤ 2 * E + E' + 26 * δ := by
    have h12 := MetricCone.dist_translate_scaled_sum v₁ v₂ (is_term_of_coordinate_selection ⊞₂ Φ) (pB ⊞₂ Φ)
    linarith [dist_triangle v₃ (v₁ ⊞₂ v₂) ((is_term_of_coordinate_selection ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)),
      dist_triangle v₃ ((is_term_of_coordinate_selection ⊞₂ Φ) ⊞₂ (pB ⊞₂ Φ)) yh]
  have hb : polynomial_sum_bound ν v₃ ≤ polynomial_sum_bound ν yh + dist v₃ yh * local_divisor_measure ν := by
    have := polynomial_sum_lipschitz ν v₃ yh
    linarith [le_abs_self (polynomial_sum_bound ν v₃ - polynomial_sum_bound ν yh)]
  have hb' : dist v₃ yh * local_divisor_measure ν ≤ (2 * E + E' + 26 * δ) * local_divisor_measure ν :=
    mul_le_mul_of_nonneg_right hd₃ ht
  set RationalMatrixFamilyBounds := Real.log (100 * R₁ / δ) with h_loc_21703
  have hR₀ : 0 ≤ R₁ := by linarith
  have h_loc_3226 : ∀ S : ℝ, 1 ≤ S → S ≤ 28 * R₁ → 2 * S / δ ≤ 100 * R₁ / δ →
      2000 * S * Real.log (2 * S / δ) ≤ 2000 * (28 * R₁) * RationalMatrixFamilyBounds := by
    intro S hS1 hS h_le_6691
    have hpos : 0 < 2 * S / δ := by positivity
    have hle_124 : 0 ≤ Real.log (2 * S / δ) := Real.log_nonneg (by
      rw [le_div_iff₀ hδ]; linarith)
    have exh_100 : Real.log (2 * S / δ) ≤ RationalMatrixFamilyBounds := Real.log_le_log hpos h_le_6691
    have := mul_le_mul hS exh_100 hle_124 (by linarith)
    nlinarith
  have hK₁ := h_loc_3226 (R₁ + R₁ + 4) (by linarith) (by linarith)
    (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have h_loc_14959 : (2 * (R₁ + R₁ + 4) + 2 * (R₁ + R₁ + 4) + 4 : ℝ) ≤ 28 * R₁ := by linarith
  have hK₃ := h_loc_3226 (2 * (R₁ + R₁ + 4) + 2 * (R₁ + R₁ + 4) + 4) (by linarith) h_loc_14959
    (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have h_loc_173 : 0 ≤ RationalMatrixFamilyBounds := Real.log_nonneg (by rw [le_div_iff₀ hδ]; nlinarith)
  have h_loc_8440 : 0 ≤ R₁ * RationalMatrixFamilyBounds := mul_nonneg hR₀ h_loc_173
  have h_loc_13320 : 0 ≤ δ * local_divisor_measure ν := mul_nonneg hδ.le ht
  nlinarith [h₁, h₂, h₃, h_le_429, hb, hb', hK₁, hK₃, h_loc_8440, h_loc_13320]

end com_125
