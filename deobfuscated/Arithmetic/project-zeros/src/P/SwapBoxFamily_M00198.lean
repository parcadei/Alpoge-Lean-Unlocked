module

public import P.PrimeParameterGrowthBound_M34466
public import P.TranslateCoordinatesBijective_M57399

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.ResidueWeights_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

variable {w : com_125.FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ]

def box_sum_comm (A B : σ → ℕ) : Box (Sum.elim A B) ≃ Box (Sum.elim B A) where
  toFun X := fun
    | .inl i => X (.inr i)
    | .inr i => X (.inl i)
  invFun Y := fun
    | .inl i => Y (.inr i)
    | .inr i => Y (.inl i)
  left_inv X := by funext s; cases s <;> rfl
  right_inv Y := by funext s; cases s <;> rfl

def swap_box_family (A B : σ → ℕ) [∀ s, NeZero (Sum.elim A B s)] [∀ s, NeZero (Sum.elim B A s)]
    (y : Inv_100 w (Box (Sum.elim A B))) : Inv_100 w (Box (Sum.elim B A)) :=
  exi_108 (box_sum_comm B A) (FiniteIndexData.uniform_fibers_of_equiv (box_sum_comm B A)) y

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.ResidueWeights_3
