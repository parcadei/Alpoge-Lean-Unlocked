import P.ExplicitBounds_M91209
import P.ExistsCurveDerivationBound_M96859

set_option autoImplicit false
namespace SmoothHypersurfaces_1
open MvPolynomial

theorem valuation_bound_of_equivariance : PointSubgroupData → EquivariantDomainMap → valuation_growth_condition_1 := by
  intro fb weierstrass_invariants_and_torsion_mem n d N s e k K _ _ _ _ x g F hd hx _ hF hs hm
  have : CharZero k := (algebraMap k ℂ).charZero
  have key := FieldCoordinateFamilies.valuation_cover_iff_coordinate_bound e x (fun l => aeval x (g l)) hx
  obtain ⟨p, m, τ, f, h, h1, h2, h3, h4⟩ := fb n d k K F _ hd hF hs (FieldCoordinateFamilies.finite_curve_derivation_bounds e x fun l => aeval x (g l))
    fun T hT O hO h_loc_9731 => hm O hO ((key O).1 ⟨T, hT, h_loc_9731⟩)
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact Or.inl ⟨h, fun α => FieldCoordinateFamilies.algebraic_of_adjoin_empty _ _ (h3 α)⟩
  refine Or.inr ⟨p, m, τ, fun i => f * tendsto_of_flat_valuation_transfer τ i, hp, (weierstrass_invariants_and_torsion_mem k K p m τ f).1 h1 h2, fun i O hO => ?_⟩
  obtain ⟨ρ, h5, abv_100⟩ := h4 O hO
  obtain ⟨t, c, z, h7, h_loc_9582, h_loc_102⟩ := (weierstrass_invariants_and_torsion_mem k K p m τ (f * tendsto_of_flat_valuation_transfer τ i)).2 O _ ρ hO h5 (abv_100 i)
  exact ⟨t, c, z, h7, fun a e i => ⟨(h_loc_9582 a e i).1, fun hb => (h_loc_9582 a e i).2 ((key O).2 hb)⟩, h_loc_102⟩

end SmoothHypersurfaces_1
