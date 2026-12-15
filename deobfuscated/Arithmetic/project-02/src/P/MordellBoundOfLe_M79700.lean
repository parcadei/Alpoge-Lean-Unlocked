import P.ModelLiftingPrinciples_M22828
import P.MordellGrowthConditionHolds_M12030

namespace w_arith.PolynomialLinearAlgebra_1

theorem mordell_bound_of_le (s g : ℕ) (pos : 0 < g) (le : g ≤ s) : genus_rank_bound_1 g s (1 / (s + 1)) (mordell_bound_1 22 s + 4 * s) :=
  DifferentialExactness.model_lifting_principles_1.top Genus_1.OppositeUnipotentFactorization.eli_100 g s _ _ pos (mordell_growth_condition_holds.2 s g pos le)

end w_arith.PolynomialLinearAlgebra_1
