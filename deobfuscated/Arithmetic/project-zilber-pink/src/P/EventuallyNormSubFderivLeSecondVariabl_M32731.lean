module
public import P.BoundedProjectiveResidueWeight_M44331
public import P.ReduceLieEquationsNeZero_M28180
public import P.BoundedParameterSetOfLoc_M68071

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeMoments
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {n : ℕ} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

theorem projective_direction_relation.eventually_norm_sub_fderiv_le_second_variable {v : OnePoint (ZMod p)} {L L' : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation E₁ E₂ v L L')
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) : siegel_uniformization_1 (exi_114 L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact PrimeIndexedMeasures.siegel_uniformization_linear_combination hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

end com_125.Cone.PrimeMoments
