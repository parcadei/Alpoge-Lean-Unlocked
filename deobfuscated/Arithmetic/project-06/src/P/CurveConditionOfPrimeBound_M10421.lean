module

public import P.DedekindFieldBound_M82324

@[expose] public section

namespace Corollaries_1

theorem curve_condition_of_prime_bound (hr : dedekind_curve_bound_2) (ho : torsion_invariant_nonzero_and_local_residue) (he : weierstrass_isogeny_condition)
    (hc : weierstrass_isogeny_bound) : j_height_bound_of_stable_torsion_subgroup := by
  obtain ⟨B, hB⟩ := he
  obtain ⟨C, hC⟩ := hc B
  refine ⟨C, fun F _ _ W p T hΔ hp h3 hT hst => ?_⟩
  obtain ⟨ρ, hρ⟩ := hr F W p T hp hT hst
  obtain ⟨h0, hw⟩ := ho F W p T ρ hΔ hp h3 hT hρ
  exact hC F p _ ρ hp h3 h0 hw (hB F W p T ρ hΔ hp h3 hT hρ)

theorem curve_condition_of_height_one (ho : dedekind_curve_principle) (hc : arithmetic_height_bound_of_order_conditions) : serre_uniformity_hypothesis := by
  obtain ⟨C, hC⟩ := hc
  exact ⟨C, fun F _ _ W p L hΔ hp h3 hf hg hd hfix =>
    hC F p _ hp (ho F W p L hΔ hp h3 hf hg hd hfix)⟩

end Corollaries_1
