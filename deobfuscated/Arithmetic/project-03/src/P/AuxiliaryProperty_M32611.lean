module
public import P.PeriodNeighborhood_M54826
public import P.UniformModelCondition_M38986

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

def auxiliary_property_1 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), uniform_degree_condition_1 g M hM → uniform_model_condition g M hM

end w_arith.AbelianHeights_1
