module
public import P.WeightedFiberComparison_M05796
public import P.ScaleRadius_M59346

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

private def local_divisor_spaces_3 : w.LocalDivisorSpaces := ⟨∅, fun _ => ProjectiveKobayashiChain.o, fun q => (w.exists_alg_closed_valuation_extension q).map_origin_eq_zero⟩

private theorem local_divisor_weight_eq_height_1 (x : w.W.M.F) : w.local_divisor_weight (local_divisor_spaces_3 w) x = w.height_1 x := by
  simp [MaskedCoefficientBounds.local_divisor_weight, local_divisor_spaces_3]

theorem FlatUltrafilterModel.exists_nearby_bounded_point {x : w.W.M.F} {R B e δ : ℝ} (hx : w.WeightedFiberEstimate x R B e) (hδ : 0 < δ) :
    ∃ y : w.W.M.F, w.type_a_weight_parity_condition y ∧ scale_radius_condition_1 y δ (R + 2 * δ) ∧ w.height_1 y ≤ B ∧ dist y x ≤ e + 2 * δ ∧
      |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * δ := by
  obtain ⟨y₀, hy₀, hd⟩ := hx
  obtain ⟨y, hf, hm, hD, hdy, h_loc_21451⟩ := hy₀.modular_transition hδ le_rfl
  refine ⟨y, hf, ?_, hD, ?_, h_loc_21451⟩
  · obtain ⟨h1, h2, h3⟩ := hm
    unfold scale_radius_condition_1
    exact ⟨h1, h2, h3⟩
  · calc dist y x ≤ dist y y₀ + dist y₀ x := dist_triangle _ _ _
      _ ≤ 2 * δ + e := add_le_add hdy hd
      _ = e + 2 * δ := by ring

theorem FlatUltrafilterModel.height_add_le_sum_with_log_error {y z : w.W.M.F} {δ S : ℝ} (hδ : 0 < δ) (hS : δ ≤ S) (exists_map_of_commuting_action : w.type_a_weight_parity_condition y)
    (finite_of_separating_valuations : w.type_a_weight_parity_condition z) (hy : scale_radius_condition_1 y δ S) (hz : scale_radius_condition_1 z δ S) :
    w.height_1 (y ⊞₂ z) ≤ w.height_1 y + w.height_1 z + w.extension_set_of_finset * S * Real.log (2 * S / δ) ∧
      (∀ s : Finset (PadicComplexValuation L), ∑ p ∈ s, w.local_pair_estimate p y z S * w.log_place_weight p ≤
        w.height_1 y + w.height_1 z + w.extension_set_of_finset * S * Real.log (2 * S / δ)) ∧
      ∀ p : PadicComplexValuation L, dist (w.map_105 p (y ⊞₂ z)) (w.map_105 p y ⊞₂ w.map_105 p z) ^ 2 ≤ 8 * S * w.local_pair_estimate p y z S := by
  have hS0 : 0 < S := hδ.trans_le hS
  have h_loc_11455 : ∀ s : Finset (PadicComplexValuation L), w.height_1 (y ⊞₂ z) + ∑ p ∈ s, w.log_place_weight p * w.local_pair_estimate p y z S ≤
      w.height_1 y + w.height_1 z + w.extension_set_of_finset * S * Real.log (2 * S / δ) := by
    intro s
    have h := w.radial_contraction.box y z δ S hδ hS exists_map_of_commuting_action finite_of_separating_valuations hy hz (local_divisor_spaces_3 w) s (fun _ _ q hq => by simp [local_divisor_spaces_3] at hq)
    simpa only [local_divisor_weight_eq_height_1] using h
  refine ⟨?_, fun s => ?_, fun p => ?_⟩
  · simpa using h_loc_11455 ∅
  · have h0 := Ext.lie_word_height_nonneg w.toExt (Ext.estimate_add_pairing_le w.toExt exists_map_of_commuting_action finite_of_separating_valuations)
    have h1 := h_loc_11455 s
    have h2 : ∑ p ∈ s, w.local_pair_estimate p y z S * w.log_place_weight p = ∑ p ∈ s, w.log_place_weight p * w.local_pair_estimate p y z S :=
      Finset.sum_congr rfl fun p _ => mul_comm _ _
    linarith
  · have e := MaskedCoefficientBounds.pair_form_comparison w.toMaskedCoefficientBounds p exists_map_of_commuting_action finite_of_separating_valuations hS0
    have i := MaskedCoefficientBounds.bilinear_form_le_residue w.toMaskedCoefficientBounds p y z
    linarith

end com_125.Field.Quantitative_1
