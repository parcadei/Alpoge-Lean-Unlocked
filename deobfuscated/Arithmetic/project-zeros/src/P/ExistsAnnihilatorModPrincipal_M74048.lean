module

public import P.AdjointRelationOfTraceSqEq_M88747

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {K : Type} [Field K] (W : NormalizedMeasureAction K)

def exists_annihilator_mod_principal (B : FilteredNilpotentGenerators) (ϱ : ℝ≥0) (y : W.M.F) : W.M.F := (y ⊞₂ ϱ • B.top W) ⊞₂ ϱ • B.exi_106 W

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
