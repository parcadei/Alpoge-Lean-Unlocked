module

public import P.ExistsMultipleOfEigenvalueMem_M18644

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeResidueWeight

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem uniformization_coord {𝔅 Γ : Type} [Fintype 𝔅] [DecidableEq 𝔅] [Fintype Γ] [Nonempty Γ] {Z : characteristic_locus → 𝔅 → Γ}
    (int_109 : siegel_uniformization_1 Z) (β : 𝔅) : siegel_uniformization_1 fun ω => Z ω β :=
  ((joint_iff_marginals_and_independence (E := fun α ω => Z ω α)).1 int_109).1 β

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeResidueWeight

