module
public import P.FinitePlaceOrder_M44073

@[expose] public section

namespace Corollaries_1

theorem weierstrass_arithmetic_condition_19 : szpiro_inequality := by
  intro h δ hδ
  obtain ⟨C, hC⟩ := h δ hδ
  refine ⟨C, fun W hΔ stable_subspace_of_commuting_span => le_trans ?_ (hC W hΔ stable_subspace_of_commuting_span)⟩
  have hle : |W.Δ| ≤ max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| := le_max_right _ _
  exact_mod_cast hle

end Corollaries_1
