module
public import P.AbsoluteValueExtensionLaws_M72557
public import P.LinearIndependentOfDualDerivations_M10139
public import P.ExistsAlgOfSizeOfBasis_M22196

@[expose] public section
namespace w_arith.MonotoneChainCompleteness

theorem valuation_support_bound : valuation_support_bound_1 := by
  intro hK h_loc_4808 h_loc_6143 k _ _ V τ hτ
  obtain ⟨b⟩ := h_loc_4808 k V.K V.dim (hK k V)
  obtain ⟨hT, aev_100, has_deriv_at_radial_eval⟩ := valuation_support_bound_1.exists_basis_of_algebraic_independent b h_loc_6143 τ hτ
  exact ⟨fun f => valuation_support_bound_1.exists_alg_of_size_of_basis hT f, aev_100, has_deriv_at_radial_eval⟩

end w_arith.MonotoneChainCompleteness
