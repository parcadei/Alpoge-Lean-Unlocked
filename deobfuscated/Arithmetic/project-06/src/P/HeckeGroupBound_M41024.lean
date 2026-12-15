module

public import P.DedekindArithmeticCondition_M52387
public import P.WeightedDualSumApproximation_M17285
public import P.CardSlFiberLe_M05463
public import P.SumSigmaLogExpLe_M80211

@[expose] public section

namespace Corollaries_1

theorem finite_group_bound : modular_subring_condition := by
  intro V _ _ _ c₀ c w hw hsum m₁ k hk
  exact finite_measure_condition_2.weighted_dual_sum_approximation c₀ c hw hsum m₁ hk

theorem matrix_group_finset_condition : number_field_prime_condition_61 := by
  intro F _ _ _ f hf t
  exact Matrix.SpecialLinearGroup.card_sl_fiber_le f hf t

theorem hecke_group_bound : dedekind_arithmetic_condition_8 := by
  intro b hb M
  exact ArithmeticFunction.sum_sigma_log_exp_le hb M

end Corollaries_1
