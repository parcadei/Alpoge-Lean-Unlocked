import P.ReductionAndAtlasHypotheses_M18148
import P.ProjectiveGeneratorsTrdegBound_M11245

set_option autoImplicit false

namespace ProjectiveVarieties_1

theorem valuation_polynomial_of_dehomogenization : ReductionAndAtlasHypotheses → UniformDehomogenizationBounds → exists_unit_derivation_minor_1 → specialized_root_with_unit_values := fun o _ _ N n d a b E J _ _ _ G hG hM => by
  obtain ⟨R, _, _, l, x, hl, ht, hS⟩ := ProjectiveDerivations.exi_109 o.sat (gen G) hM
  obtain ⟨e, γ, hγ⟩ := hM.canonical
  have hγ' := ((o.sat N E (gen G)).2.2.2.2.2.1 n a b e γ).1 hγ
  obtain ⟨S, hb⟩ := ProjectiveDerivations.exists_integer_basis_of_coeff_bound (n := n) o.sat o.gen o.smooth_hypersurface_condition_1 o.derive x l hl G hG hS ht fun hx => by
    obtain ⟨w, c, h1, h2, -⟩ := hγ'.2 R _ x hx.1 hx.2
    exact ⟨w, h1, h2⟩
  obtain ⟨D, hD⟩ := (o.smooth_hypersurface_condition_1 E R).2.1 n _ hb.1
  refine ⟨R, inferInstance, inferInstance, l, S, x, D, ⟨fun h => ?_, hS⟩, hl, ht, ?_, hb, hD⟩
  · simpa [hl] using congrFun h l
  · rw [← ht]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range x)

end ProjectiveVarieties_1
