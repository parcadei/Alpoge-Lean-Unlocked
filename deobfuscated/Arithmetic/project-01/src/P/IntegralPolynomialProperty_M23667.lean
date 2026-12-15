module
public import P.ApproxByComplexPointsAvoidingZeroLocus_M14724

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Filter Topology

theorem integral_polynomial_property_8 : integral_polynomial_reduction := by
  intro h_arg_10509 h_loc_25078 B A _ _ _ _ _ _ _ _ ι hι h hh y₀
  obtain ⟨u, hu, hlift⟩ := h_arg_10509 B A ι hι h hh
  obtain ⟨y, h_loc_99, hy⟩ := h_loc_25078 B u hu y₀
  choose x hxh hx using fun n => hlift (y n) (h_loc_99 n)
  refine ⟨x, hxh, fun b => ?_⟩
  have hxy : ∀ n, x n (ι b) = y n b := fun n => by
    rw [← AlgHom.comp_apply, hx n]
  simpa only [hxy] using hy b

end w_arith.AbelianHeights_1
