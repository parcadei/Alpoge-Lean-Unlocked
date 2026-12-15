import P.EquivariantRadialContraction_M02876
import P.ExistsNormalizedGenericPoint_M22247

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties_1.W

theorem equivariant_radial_contraction_of_reduction : ReductionAndAtlasHypotheses → SmoothHypersurfaces_1.EffectiveForm_1.primrec_computable_arithmetic_closure → EquivariantRadialContraction := by
  intro o _ N n A _ I
  refine ⟨fun d a b h => ⟨⟨h.integral, ?_⟩, eventually_zero_of_wronskian_eq_zero.hom h.cut, fun D hD => ⟨eventually_zero_of_wronskian_eq_zero.up hD h.cut, h.integral, h.canonical⟩⟩,
    fun h => ⟨fun g => ⟨fun k _ φ => eventually_zero_of_wronskian_eq_zero.saturated_ideal_linear_vanishing o.subst o.move g φ (h.integral k φ), ?_⟩, fun B _ ψ => ⟨fun k _ φ => ?_, ?_⟩,
      fun _ => ?_⟩⟩
  · obtain ⟨e, γ, h1⟩ := h.canonical
    exact eventually_zero_of_wronskian_eq_zero.exists_lift_of_common_zero h1
  · obtain ⟨e, γ, h1, -⟩ := (o.ideal_field_of_smooth_hypersurface N n 0 0 A I g).1 0 _ (eventually_zero_of_wronskian_eq_zero.exists_lift_for_all_common_zeros h.smooth)
    exact eventually_zero_of_wronskian_eq_zero.exists_lift_of_common_zero h1
  · rw [eventually_zero_of_wronskian_eq_zero.local_number_field_estimate]
    exact h.integral k _
  · exact eventually_zero_of_wronskian_eq_zero.exists_lift_of_common_zero (uniform_lie_comparison.integrability_bounds_map ψ I _ (eventually_zero_of_wronskian_eq_zero.exists_lift_for_all_common_zeros h.smooth))
  · obtain ⟨L, _, ψ, x, hx⟩ := eventually_zero_of_wronskian_eq_zero.exi_109 (I := I) fun k _ φ => (h.integral k φ).imp fun P hP => ⟨hP.1, hP.2.1⟩
    obtain ⟨w, hw, -⟩ := h.smooth L ψ x hx.1 hx.2
    exact eventually_zero_of_wronskian_eq_zero.le hw

end ProjectiveVarieties_1.W
