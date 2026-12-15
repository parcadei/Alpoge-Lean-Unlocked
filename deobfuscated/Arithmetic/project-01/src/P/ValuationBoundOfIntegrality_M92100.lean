import P.EtaleSolutionProductRatio_M43977

set_option autoImplicit false
namespace UniformBounds_1.GeneratedSubfields
theorem valuation_bound_of_integrality_2 : UniformBounds_1.lang_of_even_theta_and_invariance := by
  intro exists_uniform_lattice_bound_1 local_orbit_comparison k _ _ _ N δ d
  choose μ hμ using exists_uniform_lattice_bound_1 k N
  obtain ⟨B, hB⟩ := local_orbit_comparison μ k N δ d
  refine ⟨B, fun t ht K hK X hX => ?_⟩
  obtain ⟨𝒵, a, b, c⟩ := hB t ht K hK X hX
  refine ⟨𝒵, a, b, fun Z int_109 => ?_⟩
  obtain ⟨i, e, l, eventually_one_le_weighted_norm_sq, n⟩ := c Z int_109
  exact ⟨i, eventually_one_le_weighted_norm_sq.imp fun T h => ⟨fun A m => (h.1 A m).trans l, h.2⟩, fun e' h => n (hμ e Z eventually_one_le_weighted_norm_sq e' h)⟩
end UniformBounds_1.GeneratedSubfields
