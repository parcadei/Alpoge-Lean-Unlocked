module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.PolarConeDistanceBound_M24212

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LocalFieldMeasures

theorem polar_cone_distance_bound_1 (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) {y z h_arg_8944 h_arg_11851 : w.W.M.F} {R₁ R₂ B₁ B₂ ε₁ ε₂ δ : ℝ}
    (hy : w.IsRat y R₁ B₁) (hz : w.IsRat z R₂ B₂) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hN : mem_polar_cone_1 (h_arg_8944 ⊞₂ h_arg_11851))
    (hd₁ : dist y h_arg_8944 ≤ ε₁) (hd₂ : dist z h_arg_11851 ≤ ε₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ u : w.W.M.F, w.IsRat u (w.extension_set_of_finset * (R₁ + R₂ + 1))
        (B₁ + B₂ + 2 * w.extension_set_of_finset * (R₁ + R₂ + 1) * Real.log (2 * (R₁ + R₂ + 1) / δ)) ∧
      isi_100 (exi_148 u) ≤ δ ∧ dist u (h_arg_8944 ⊞₂ h_arg_11851) ≤ 4 * (w.extension_set_of_finset + 1) * (ε₁ + ε₂ + 5 * δ) := by
  exact polar_cone_distance_bound w hy hz hR₁ hR₂ hN hd₁ hd₂ hδ hδ1

end LocalFieldMeasures

end ExtendedRiemannHypothesis_1
