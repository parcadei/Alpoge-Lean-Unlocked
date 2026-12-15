module
public import P.DistLeOfRareResidueError_M33057
public import P.EventuallyAndOfFieldExtensions_M51302
public import P.HeightScalarAction_M72815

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

theorem uniform_bound_of_generated_algebra (w : FlatUltrafilterModel L) (ω : indexed_polynomial_family_parameter_condition) (hω : w.GeneratedFunctionAlgebra ω) {S δ : ℝ} (hS : 100 ≤ S) (hc : w.extension_set_of_finset ≤ S)
    (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ} (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S)
    (hΛ : S ^ 10 ≤ ω.Λ) {y z : w.W.M.F} (hy : w.IsRat y R B) (hz : w.IsRat z R' B') :
    ∃ v, w.IsRat v (R + R' + δ) (B + B' + 10 * w.extension_set_of_finset * (R + R' + 1) * Real.log S) ∧ dist v (y ⊞₂ z) ≤ δ ∧
      ω.hol_101 δ fun P => dist (w.dist_le_of_rare_residue_error P v) (w.dist_le_of_rare_residue_error P y ⊞₂ w.dist_le_of_rare_residue_error P z) ≤ δ ∧
        dist y z ≤ dist (w.dist_le_of_rare_residue_error P y) (w.dist_le_of_rare_residue_error P z) + δ := by
  obtain ⟨v, h1, h2, -, h3⟩ := rational_pair_estimate w ω hω hS hc hδ hδ₁ hR hR' hB hB' hΛ hy hz
  exact ⟨v, h1, h2, h3⟩

end com_125.Field.Quantitative_1
