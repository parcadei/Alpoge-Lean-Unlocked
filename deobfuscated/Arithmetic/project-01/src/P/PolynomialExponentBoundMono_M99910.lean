import P.ExistsChartForParameterFiber_M12966

noncomputable section
namespace w_arith.FixedDegree_1
open Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses

theorem polynomial_exponent_bound_mono : polynomial_exponent_bound_mono_1 := by
  intro p _ m K ι _ _ Q D k k' e ε N hk hQ
  obtain ⟨R, hR, complex_function_pairing⟩ := hQ
  refine ⟨R, mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hR a ha).trans (by exact_mod_cast hk), complex_function_pairing⟩

end w_arith.FixedDegree_1
