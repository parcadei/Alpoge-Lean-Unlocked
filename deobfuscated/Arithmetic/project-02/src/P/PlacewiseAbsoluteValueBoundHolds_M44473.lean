import P.ExistsChartForParameterFiber_M53953

namespace w_arith.ExtensionMatrices

open NumberField IsDedekindDomain

theorem placewise_absolute_value_bound_holds : placewise_absolute_value_bound := by
  intro F _ _ w
  obtain ⟨π, hπ⟩ := (FinitePlace.maximalIdeal w).valuation_exists_uniformizer F
  refine ⟨π, ?_⟩
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', hπ,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [NNReal.coe_zpow, NNReal.coe_natCast]
  convert zpow_neg_one (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) using 2
  first
    | rfl
    | simp [WithZero.exp]

end w_arith.ExtensionMatrices
