import P.WeightedFiltrationMonotone_M06270
import P.MemWeightFiltrationOfWitt_M56317
import P.WittConditionUniversalPolynomial_M53107
import P.BinaryRelationSubstitution_M98171
import P.BinaryAdjointProjectionApply_M92045
import P.PolynomialDegreeEstimate_M61144

namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
theorem polynomial_rank_bound : polynomial_system_condition_5 := by
  intro m N p _ hp K _ _ Q γ h₀ h₁ h₂
  have e : ExplicitBounds_1.PolynomialGrowthBounds.size_bound_3 (2 * (m + 1 - 1)) N = (N + 2 * m + 4) ^ (4 * m + 2) := by
    rw [show 4 * m + 2 = 2 * (2 * m) + 2 by ring]
    rfl
  obtain ⟨h, δ, a, b, c, f⟩ :=
    ExplicitBounds_1.PolynomialGrowthBounds.polynomial_degree_estimate_15 (m + 1) N p m.succ_pos (e ▸ hp) K Q γ h₀ h₁ h₂
  refine ⟨h, δ, a, b, e ▸ c, ?_⟩
  convert f using 2
  push_cast
  ring

theorem prime_submodule_property : indexed_polynomial_condition_1 := prime_family_bound_of_estimates polynomial_rank_bound prime_polynomial_submodule_condition
    prime_polynomial_finset_condition auxiliary_polynomial_condition_3 prime_field_polynomial_condition_3

end ExplicitBounds_1.EffectiveSubspace_1

